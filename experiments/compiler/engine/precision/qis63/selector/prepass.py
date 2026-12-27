"""Bounded physical-axis search before the optional projection computation.

All probes and Newton proposals use integers on a fixed dyadic grid. Proposals
are not proofs. Only lift._certify can emit a box. Failure, including a
singular Jacobian or a missed branch, must leave full elimination available.
"""
from dataclasses import replace
from fractions import Fraction
from math import isqrt

from selector.forms import blocks, equations
from selector.lift import _chart, _certify, _cubic, _ratio, _seeds, _Unresolved


# Both compact output charts. The order is fixed, independent of input.
_PROBES = (5, 7, 3, 1, 6, 4, 2, 8)
_MAX_SEEDS = 24
_MAX_UPDATES = 27


def _condition(f):
    """Shear nearly parallel frame columns, solely during the search.

    E=e[k] has largest absolute value in e. Replace e by E e, and h by
    Q(E h - h[k] e) for a positive power of two Q. The unpadded e-column
    in each block has degree two. Recover it by dividing out 1+w² before
    forming h[k] times that column. The proof always uses the original f.
    """
    k = max(range(3), key=lambda j: abs(f.e[j]))
    E = f.e[k]
    residual = max(abs(E*h[j]-h[k]*f.e[j]) for h in (f.h0, f.h1) for j in range(3))
    gap = (E*E).bit_length()-residual.bit_length()
    if not residual or gap < 8:
        return f, None
    Q = 1 << gap
    hp = (f.h0[k], f.h1[k], -f.h0[k])

    def change(cell):
        e, h = cell
        v = (e[0], e[1], e[4])
        new = [Q*(E*z-sum(p*v[i-j] for j, p in enumerate(hp) if 0 <= i-j < 3))
               for i, z in enumerate(h)]
        return [[E*z for z in e], new]

    H, K = ([[change(cell) for cell in row] for row in M] for M in (f.H, f.K))
    scale = max(abs(c) for M in (H, K) for row in M for cell in row
                for r in cell for z in r for c in z)
    h0, h1 = (tuple(Q*(E*z-h[k]*e) for z, e in zip(h, f.e)) for h in (f.h0, f.h1))
    frame = replace(f, e=tuple(E*z for z in f.e), h0=h0, h1=h1,
                    H=H, K=K, scale=1 << scale.bit_length())

    def restore(t, w, S, inverse):
        # In homogeneous coordinates the new pair (a,b) maps to
        # (a E (u²+v²)-b Q h[k], b Q E (u²+v²)) in the original frame.
        it, iy = inverse
        u, v = (w, S) if iy else (S, w)
        a, b = (t, S) if it else (S, t)
        d = E*(u*u+v*v)
        c = f.h0[k]*(u*u-v*v)+f.h1[k]*u*v
        a, b = d*a-Q*c*b, Q*d*b
        if abs(a) < abs(b):
            return (S*a)//b, (True, iy)
        return (S*b)//a, (False, iy)
    return frame, restore


def _newton(f, precision):
    """Return a fixed-point proposal step. No interval claim is made here."""
    S = 1 << precision

    class Point:
        __slots__ = ('v', 'dt', 'dw')

        def __init__(self, value, dt=0, dw=0):
            self.v, self.dt, self.dw = value, dt, dw

        def __neg__(self):
            return Point(-self.v, -self.dt, -self.dw)

        def __add__(self, y):
            if isinstance(y, int):
                return Point(self.v+y*S, self.dt, self.dw)
            return Point(self.v+y.v, self.dt+y.dt, self.dw+y.dw)

        __radd__ = __add__

        def __sub__(self, y):
            return self + (-y)

        def __mul__(self, y):
            if isinstance(y, int):
                return Point(self.v*y, self.dt*y, self.dw*y)
            return Point((self.v*y.v) >> precision,
                         (self.v*y.dt+self.dt*y.v) >> precision,
                         (self.v*y.dw+self.dw*y.v) >> precision)

        __rmul__ = __mul__

        def sqrt(self):
            if self.v <= 0:
                raise _Unresolved('nonpositive proposed Q')
            r = isqrt(self.v*S)
            return Point(r, self.dt*S//(2*r), self.dw*S//(2*r))

    def scale(x):
        return Point(x*S//f.scale)

    def step(t, w):
        H, K = blocks(f, Point(t, S), Point(w, 0, S), scale)
        B, F, _ = equations(H, K, lambda q: q.sqrt())
        det = B.dt*F.dw-B.dw*F.dt
        if not det:
            raise _Unresolved('singular proposed Jacobian')
        return ((F.dw*B.v-B.dw*F.v)*S//det,
                (B.dt*F.v-F.dt*B.v)*S//det)
    return step


def _selections(f, S):
    # At most _MAX_SEEDS proposals, even when singular Bernstein cells overlap.
    count = 0
    for k in _PROBES:
        for inv_y in ((True, False) if k < 8 else (False,)):
            chart = _chart(f, False, inv_y)
            for t, inv_t in _seeds(_cubic(chart, k, 8), S, 24):
                yield t, k*(S//8), (inv_t, inv_y)
                count += 1
                if count == _MAX_SEEDS:
                    return


def candidates(f, bits):
    """Yield (rational x, spin, witness) acceptable to selector.lift.replay.

    The z interval is an enclosure of the image of the proof box only.
    It is *not* an isolating interval for a root of the projection.
    """
    if type(bits) is not int or bits < 1:
        raise ValueError('bits must be a positive integer')
    search, restore = _condition(f)
    # The inverse chart shear can magnify the midpoint enclosure.
    # Spend more guard bits for high-precision sheared proposals only.
    guarded = restore is not None and bits > 320
    precision = (3 if guarded else 2)*bits+128
    S = 1 << precision
    radius = S >> (bits+(bits//2 if guarded else 48))
    steps = {}
    seen = set()
    for seed, (t, w, inverse) in enumerate(_selections(search, S), 1):
        if inverse not in steps:
            steps[inverse] = _newton(_chart(search, *inverse), precision)
        try:
            for update in range(1, _MAX_UPDATES+1):
                dt, dw = steps[inverse](t, w)
                t, w = t-dt, w-dw
                if not radius < w <= 2*S or abs(t) > 2*S:
                    raise _Unresolved('probe left its chart')
                if max(abs(dt), abs(dw)) < radius:
                    break
            else:
                continue
            if restore is not None:
                t, inverse = restore(t, w, S, inverse)
            # Avoid repeated recovery attempts on the same local root.
            key = (inverse, round(Fraction(t, radius)), round(Fraction(w, radius)))
            if key in seen:
                continue
            def z(k):
                r = Fraction(k*k-S*S, S*k)
                return -r if inverse[1] else r
            lo, hi = sorted((z(w-radius), z(w+radius)))
            x, spin = _certify(f, lo, hi, bits, precision, (t, w), radius, inverse)
        except _Unresolved:
            continue
        seen.add(key)
        yield x, spin, dict(method='dyadic_krawczyk', bits=bits,
                            working_bits=precision, point=[hex(t), hex(w)],
                            radius=hex(radius), reciprocal=list(inverse),
                            z_interval=[_ratio(lo), _ratio(hi)],
                            source='prepass', seed=seed, updates=update,
                            sheared=restore is not None)
