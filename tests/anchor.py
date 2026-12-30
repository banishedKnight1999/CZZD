"""Independent residue certificate for the 294-degree projection.
CPython 3.10+ standard library. No third-party dependencies.
Run with 'python3 -BS tests/anchor.py'. Do not disable assertions.
The 655 evaluations also cover the first 295 nodes used for an interpolation check.
Ascending coefficient lists. All reductions use F_1009.
"""

import json
from hashlib import sha256
from math import isqrt, prod

P = 1009
I = 469
assert __debug__ and (I * I + 1) % P == 0 and all(P % j for j in range(2, isqrt(P) + 1))


def inv(x):
    return pow(x, -1, P)


h = inv(2)


def tr(A):
    return sum(row[i] for i, row in enumerate(A))


def tp(A):
    return list(zip(*A))


def mul(A, B):
    bt = tp(B)
    return [[sum(x * y for x, y in zip(u, v)) for v in bt] for u in A]


def add(*A):
    return [[sum(col) for col in zip(*rows)] for rows in zip(*A)]


def sc(x, A):
    return [[v * x for v in row] for row in A]


def sub(A, B):
    return add(A, sc(-1, B))


def eye(n):
    return [[+(i == j) for j in range(n)] for i in range(n)]


def mod(A):
    return [[a % P for a in b] for b in A]


def kron(A, B):
    return [[x * y for x in a for y in b] for a in A for b in B]


def det(a):
    """Scalar elimination over the residue field."""
    m = mod(a)
    d = 1
    for k in range(len(a)):
        j = next((u for u in range(k, len(m)) if m[u][k]), None)
        if j is None:
            return 0
        if j != k:
            d = -d
            m[k], m[j] = m[j], m[k]
        d = d * m[k][k] % P
        s = inv(m[k][k])
        for i in range(k + 1, len(m)):
            q = s * m[i][k] % P
            if q:
                m[i][k:] = [(x - q * y) % P for x, y in zip(m[i][k:], m[k][k:])]
    return d


def det3(A):
    (a, b, c), (d, e, f), (g, j, k) = A
    return a * (e * k - j * f) - b * (d * k - f * g) + c * (d * j - e * g)


def shift(f, n):
    return [[0] * i + list(f) + [0] * (n - i - 1) for i in range(n)]


def res(f, g):
    return det(shift(f, len(g) - 1) + shift(g, len(f) - 1))


def trim(f):
    while f and f[-1] % P == 0:
        f.pop()
    return f


def divide(f, g):
    rem = trim([x % P for x in f])
    q = [0] * (len(rem) - len(g) + 1)
    u = inv(g[-1])
    while len(rem) >= len(g):
        a = (rem[-1] * u) % P
        q[len(rem) - len(g)] = a
        rem[-len(g) :] = [(x - a * y) % P for x, y in zip(rem[-len(g) :], g)]
        trim(rem)
    return q, rem


def gcddeg(f, g):
    while g:
        f, g = g, divide(f, g)[1]
    return len(f) - 1


def times(f, g):
    a = [0] * (len(f) + len(g) - 1)
    for k, t in enumerate(f):
        for j, x in enumerate(g):
            a[k + j] += t * x
    return [v % P for v in a]


def power(f, j):
    r = [1]
    for _ in range(j):
        r = times(r, f)
    return r


def ev(f, x):
    t = 0
    for y in f[::-1]:
        t = (t * x + y) % P
    return t


def dx(f):
    return [j * t % P for j, t in enumerate(f)][1:]


def fit(pairs):
    """Incremental Newton interpolation, arbitrary distinct nodes."""
    f = []
    p = [1]
    for x, y in pairs:
        a = (y - ev(f, x)) * inv(ev(p, x)) % P
        f = [(v + a * u) % P for v, u in zip(f + [0], p)]
        p = [(r - x * s) % P for r, s in zip([0] + p, p + [0])]
    return f


def interp(vals):
    return fit(list(enumerate(vals)))


def data(k):
    vectors = [
        [-k, -k, 1, k, -k, -k, k, -k],
        [k, -1, -1, k, -1, 1, k, -1],
        [k, 1, 1, k, -k, 1, k, -k],
        [k, -1, -k, -k, k, 1, 1, 1],
    ]
    U = eye(8)
    for v in vectors:
        w = [x if abs(x) == 1 else -x for x in v]
        assert sum(x * y for x, y in zip(v, w)) % P == 8
        U = mod(sub(U, sc(inv(4), mul([[x] for x in v], mul([w], U)))))
    assert det(U) == 1
    return U


V, Vc = data(I), data(-I)
assert mod(mul(V, tp(Vc))) == eye(8)
assert pow(192, 4, P) == P - 1 and 192 * 247 % P == 1


def signs(mult, A):
    arr = []
    for k in range(256):
        d = [(-1) ** (k >> j & 1) for j in range(8)]
        arr.append(det(add(eye(8), [[(mult * m) * x for x in r] for m, r in zip(d, A)])))
    assert all(arr)
    return arr


det1 = signs(192, V)
det2 = signs(247, Vc)
assert det1[:4] == [320, 720, 280, 209] and prod(det1) % P == 553
assert all(w == (-1) ** k.bit_count() * v % P for k, (v, w) in enumerate(zip(det1, det2)))


def spin(k):
    X, Y, Z = [[0, 1], [1, 0]], [[0, -k], [k, 0]], [[1, 0], [0, -1]]
    return X, Y, Z


def ext(k):
    X, Y, Z = spin(k)
    Es = [mod(sc(k, kron(Y, mul(Y, U)))) for U in (X, Y, Z)]
    return [[(a, b, V[a][b]) for a in range(4) for b in range(a + 1, 4) if V[a][b]] for V in Es]


E, Ec = ext(I), ext(-I)
sig = [kron(u, eye(4)) for u in spin(I)]
obs = [mod(mul(mul(V, x), tp(Vc))) for x in sig]
T = [[tr(mul(m, v)) * inv(8) % P for v in sig] for m in obs]
assert T == [[418, 265, 199], [607, 281, 798], [820, 410, 0]]
Tx, Ty, Tz = tp(T)
e = [(Tx[j - 2] * Tz[j - 1] - Tx[j - 1] * Tz[j - 2]) % P for j in range(3)]
assert e == [481, 731, 881]
assert (Tx[0] * Tz[2] - Tx[2] * Tz[0]) % P == 278


def quartics(A):
    """f_j(xi), ascending powers of xi_1 / xi_0."""

    def val(x, t):
        return det(
            [
                [
                    A[i][j] + x * A[i][j + 4] + t * (A[i + 4][j] + x * A[i + 4][j + 4])
                    for j in range(4)
                ]
                for i in range(4)
            ]
        )

    return [interp(vals) for vals in tp([interp([val(x, t) for t in range(5)]) for x in range(5)])]


fs, fsbar = quartics(V), quartics(Vc)


def sd(f, z):
    a, b, c, d, m = f
    S = [((u + w) * (z * z + 2) + (y - x) * z + 2 * v) % P for u, x, v, y, w in zip(*f)]
    D = [((w - u) * z + x + y) % P for u, x, v, y, w in zip(*f)]
    return S, D


def minors(z, polys=fs):
    S, D = sd(polys, z)
    m = shift(S, 3) + shift(D, 3)
    return [det([row[:k] + row[k + 1 :] for row in m]) for k in [0, 6]]


M0, M6 = [interp(v) for v in tp([minors(z) for z in range(10)])]
assert M0 == [128, 343, 187, 79, 524, 641, 568, 745, 758, 710]
assert M6 == [776, 22, 175, 822, 889, 60, 363, 553, 33, 772]
assert res(M0, M6) == 26


def Ahat(f):
    return interp([res(*sd(f, z)) * inv(16) % P for z in range(13)])


aa = times(Ahat(fs), Ahat(fsbar))
# Re-evaluate the two holomorphic constructions on the scaled pair G+, G-.
scaled = quartics(mod(sc(192, V)))
scaledbar = quartics(mod(sc(247, Vc)))
assert scaled == mod(sc(pow(192, 4, P), fs))
assert scaledbar == mod(sc(pow(247, 4, P), fsbar))
assert times(Ahat(scaled), Ahat(scaledbar)) == aa
assert all(minors(z, scaled) == minors(z) for z in range(10))


def spinblocks(x):
    A = add(*(sc(a, O) for a, O in zip(x, obs)))
    return [
        mod([r[4 * j : 4 * j + 4] for r in A[4 * i : 4 * i + 4]])
        for i in range(2)
        for j in range(2)
    ]


def yhor(t):
    tau = [2 * t * a + (1 - t * t) * b for a, b in zip(Tx, Tz)]
    return [tau[2] % P, 0, (-tau[0]) % P]


def Bproj(x, t):
    A, B, C, D = spinblocks(x)
    H = add(A, sc(t, add(B, C)), sc(t * t, D))
    assert tr(H) % P == 0
    return tr(mul(H, mul(H, H))) % P


be, bh = [
    interp([Bproj(e if j == 0 else yhor(t), t) for t in range(d + 1)])
    for j, d in enumerate((6, 12))
]
assert be == [349, 781, 15, 280, 994, 781, 660] and bh == [
    676,
    875,
    90,
    440,
    462,
    614,
    776,
    395,
    462,
    569,
    90,
    134,
    676,
]
assert res(be, bh) == 994


class C:
    """F_p[c]/(c^3-u*c^2-v*c-w). The specialization changes at each z."""

    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=0):
        self.a = a % P
        self.b = b % P
        self.d = d % P

    def __add__(x, y):
        if type(y) == int:
            return C(x.a + y, x.b, x.d)
        return C(x.a + y.a, x.b + y.b, x.d + y.d)

    __radd__ = __add__

    def __neg__(x):
        return C(-x.a, -x.b, -x.d)

    def __sub__(x, y):
        return x + (-y)

    def __mul__(x, y):
        if type(y) == int:
            return C(x.a * y, x.b * y, x.d * y)
        a, b, d = x.a, x.b, x.d
        i, j, k = y.a, y.b, y.d
        u, v, w = C.modulus
        z = d * k
        t = d * j + b * k + u * z
        return C(
            a * i + w * t, a * j + b * i + w * z + v * t, a * k + b * j + d * i + v * z + u * t
        )

    __rmul__ = __mul__

    def coeff(x):
        return [x.a, x.b, x.d]


def start(b):
    assert b[3] % P
    i = -inv(b[3])
    C.modulus = [i * x % P for x in b[2::-1]]


def norm(x):
    e = C(0, 1, 0)
    return det([x.coeff(), (x * e).coeff(), (x * e * e).coeff()])


class R:
    """C[r]/(r^2-q). Both radicals are evaluated together."""

    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a = a
        self.b = b

    def __add__(x, y):
        if type(y) == int:
            return R(x.a + y, x.b)
        return R(x.a + y.a, x.b + y.b)

    __radd__ = __add__

    def __neg__(x):
        return R(-x.a, -x.b)

    def __sub__(x, y):
        return x + (-y)

    def __mul__(x, y):
        if type(y) == int:
            return R(x.a * y, x.b * y)
        return R(x.a * y.a + R.q * (x.b * y.b), x.a * y.b + x.b * y.a)

    __rmul__ = __mul__


def marker(A, B, W):
    """L=A+w B, w^2=W. Form N(L)=C0+w C1 by exterior minors."""

    def second(i, j):
        a = b = 0
        for r, s, u in E[i]:
            for k, l, v in Ec[j]:
                m = u * v * h % P
                for t, d, mult in ((k, l, m), (l, k, -m)):
                    a += mult * (A[r][t] * A[s][d] + W * (B[r][t] * B[s][d]))
                    b += mult * (A[r][t] * B[s][d] + B[r][t] * A[s][d])
        return a, b

    pairs = [[second(i, j) for j in range(3)] for i in range(3)]
    U, V = [[[pair[k] for pair in row] for row in pairs] for k in (0, 1)]
    D = sub(mul(V, U), mul(U, V))
    return det3(add(D, tp(D)))


def traceprod(M, N):
    return sum(M[i][j] * N[j][i] for i in range(4) for j in range(4))


def at(z=None, *, reduction=False, axis=1, leading_only=False):
    """z=None obtains the leading projection by the homogeneous t=0 chart."""
    if z is None:
        f = [0, 0, 0]
        W = 1
        j, k = (axis + 1) % 3, (axis + 2) % 3
        f[j] = -Tz[k] % P
        f[k] = Tz[j] % P

        def blocks(x):
            H, G, K, J = spinblocks(x)
            return H, sc(0, H), mod(sc(h, add(K, G))), mod(sc(h, sub(K, G)))
    else:
        U = [(2 * a - z * b) % P for a, b in zip(Tx, Tz)]
        f = [0, 0, 0]
        j, k = (axis + 1) % 3, (axis + 2) % 3
        f[j] = -U[k] % P
        f[k] = U[j] % P
        W = (z * z + 4) % P

        def blocks(x):
            a, b, c, d = spinblocks(x)
            return (
                mod(add(b, c, sc(z * h, sub(d, a)))),
                mod(sc(h, add(d, a))),
                mod(sub(sub(d, a), sc(z * h, add(b, c)))),
                mod(sc(h, sub(c, b))),
            )

    H0, H1, K0, K1 = blocks(e)
    J0, J1, G0, G1 = blocks(f)

    def bval(c):
        H = mod(add(H0, sc(c, J0)))
        J = mod(add(H1, sc(c, J1)))
        assert tr(H) % P == tr(J) % P == 0
        return (traceprod(H, mul(H, H)) + 3 * W * traceprod(H, mul(J, J))) % P

    b = interp([bval(k) for k in range(4)])
    if leading_only:
        return (b + [0] * 4)[3]
    if z is not None:
        if not b[3]:
            return
    else:
        assert b == [[349, 531, 478, 475], [349, 979, 956, 676], [349, 576, 692, 211]][axis]
    start(b)

    def lift(U, V):
        return [[C(u, v) for u, v in zip(r, s)] for r, s in zip(U, V)]

    A, B = lift(K0, G0), lift(K1, G1)
    D = sub(mul(A, A), sc(W, mul(B, B)))
    D1 = sub(mul(A, B), mul(B, A))
    assert tr(D1).coeff() == [0, 0, 0]
    s = h * tr(D)
    q = h * (s * s - h * (traceprod(D, D) + W * traceprod(D1, D1)))
    d = s * s - 4 * q
    x2 = sum(C(x, y) * C(x, y) for x, y in zip(e, f))
    Q = pow(b[3], 4, P) * norm(q) % P
    E = pow(b[3], 4, P) * norm(d) % P
    X = pow(b[3], 2, P) * norm(x2) % P
    R.q = q

    def wrap(U, V):
        return [[R(x, y) for x, y in zip(r, s)] for r, s in zip(U, V)]

    L0 = wrap(sub(sc(s, A), add(mul(A, D), sc(W, mul(B, D1)))), A)
    L1 = wrap(sub(sc(s, B), add(mul(A, D1), mul(B, D))), B)
    t = marker(L0, L1, W)
    Z = t.a * t.a - q * t.b * t.b
    if reduction:
        return b + [
            a * pow(b[3], m, P) % P
            for g, m in [(Z, 70), (t.a, 34), (t.b, 32), (s, 0), (q, 2)]
            for a in g.coeff()
        ]
    pi = pow(b[3], 72, P) * norm(Z) % P
    return [pi, Q, E, X, b[0], b[3], res(b, dx(b)), norm(t.b), norm(t.a)]


def digest(f):
    return sha256(",".join(map(str, f)).encode()).hexdigest()


def verify():
    ref = at()
    assert ref[:7] == [649, 119, 650, 648, 349, 676, 83]
    pairs = [(z, at(z)) for z in range(655)]
    assert all(row is not None for _, row in pairs)
    degrees = (630, 36, 36, 12, 3, 6, 24, 297, 315)
    tables = []
    for i, (degree, pad) in enumerate(zip(degrees, (0, 0, 0, 0, 0, 0, 0, 34, 36))):
        sample = [(z, y[i] * pow(y[5], pad, P) % P) for z, y in pairs]
        g = fit(sample[: degree + 1])
        assert g[-1] and all(ev(g, z) == v for z, v in sample)
        tables.append(g)
    Z, Q, H, X, B, L, J, TB, TA = tables
    leading = [v[-1] for v in tables]
    assert leading == [649, 119, 650, 648, 660, 676, 83, 190, 950]
    W = [4, 0, 1]
    assert len(aa) == 25 and aa[-1] == 753
    R = times(Q, H)
    exceptions = [[z for z, row in pairs if row[k] == 0] for k in (5, 1, 2)]
    assert exceptions == [[], [476, 537], []]
    assert all(y[5] * y[1] * y[2] % P for _, y in pairs[:295])
    avoid = {
        k: gcddeg(R, g)
        for k, g in zip(("derivative", "b3", "B_disc_factor", "x2", "W"), (dx(R), L, J, X, W))
    }
    assert not any(avoid.values())
    S342, r = divide(Z, times(power(Q, 6), power(H, 2)))
    assert not r and len(S342) == 343
    S, r = divide(times(S342, aa), power(Q, 2))
    assert not r and len(S) == 295 and S[-1]
    assert S[-1] == 450
    # Direct interpolation at z=0,...,294. Agreement is tested coefficientwise.
    S295 = fit(
        [(z, y[0] * ev(aa, z) * inv(pow(y[1], 8, P) * pow(y[2], 2, P)) % P) for z, y in pairs[:295]]
    )
    assert S == S295
    assert times(Z, aa) == times(S295, times(power(Q, 8), power(H, 2)))
    tests = {
        "derivative": dx(S),
        "W": W,
        "Q": Q,
        "E": H,
        "x2": X,
        "b0": B,
        "b3": L,
        "B_disc_factor": J,
        "P1norm": TB,
        "P0norm": TA,
        "AAbar": aa,
    }
    # A dynamically chosen coordinate must stay finite at EVERY compatible
    # output. At c=infinity the unnormalized cubic coefficient has degree
    # <=6 in z. Interpolate at 7 nodes and use 18 additional checks.
    proj = []
    assert e == [481, 731, 881]
    for j in range(3):
        values = [at(z, axis=j, leading_only=True) for z in range(25)]
        poly = interp(values[:7])
        assert len(poly) == 7 and all(ev(poly, k) == v for k, v in enumerate(values))
        assert poly[-1] == at(axis=j, leading_only=True)
        if j == 1:
            assert poly == L
        proj.append(poly)
        tests["b3_axis_" + str(j)] = poly
    g = {k: gcddeg(S, z) for k, z in tests.items()}
    assert not any(g.values())
    assert all(ev(S, z) for z in range(P))
    return dict(
        chart_first_four=det1[:4],
        minors=[M0, M6],
        B_e=be,
        B_h=bh,
        input_normal=e,
        projected_leading=proj,
        scaled_holomorphic_checks=True,
        A_norm_degree=len(aa) - 1,
        A_norm_lead=aa[-1],
        node_zeros_lambda3_Q_E=exceptions,
        first_295_exact=True,
        S_mod_1009_low_to_high=S,
        prime=P,
        i=I,
        chart_determinants_checked=512,
        chart_product=prod(det1) % P,
        four_tests=[278, res(M0, M6), res(be, bh), ref[0]],
        nodes=len(pairs),
        degrees=degrees,
        leading=leading,
        QE_gcd_degrees=avoid,
        reduced_degrees=[len(S342) - 1, len(S) - 1],
        reduced_lead=S[-1],
        coprimality_gcd_degrees=g,
        roots_in_base_field=0,
        monic_294_sha256=digest([x * inv(S[-1]) % P for x in S]),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    extra = [at(axis=j)[:7] for j in range(3)]
    assert extra == [
        [467, 396, 357, 81, 349, 475, 28],
        [649, 119, 650, 648, 349, 676, 83],
        [542, 275, 332, 437, 349, 211, 241],
    ]
    print(json.dumps(dict(regular=verify(), cuts=extra), indent=2))
