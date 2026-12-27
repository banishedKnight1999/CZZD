"""v17 Sections 10 and 15 with certified outward scalar arithmetic.

The preconditions here are the normalized, coplanar shared axes and linked
phases returned by the source recoveries. Only the final fused word is
rounded. We freely choose spectator frames before the final output check.
"""
from balls import *

EZ = vec([0, 0, 1])


def _half(z):
    """Section 10 principal half on the circle, including the -1 pole."""
    z = c(z)
    x, y = z.real, z.imag
    if x.hi >= 0:
        return circle_sqrt(z)
    # x < 0 and y = 0 is exactly -1 by the unit-circle premise.
    if not y.sign():
        return I
    b = y.sign()*sqrt((1-x)/2)
    return c(y/(2*b), b)


def common_meridian_bases(left, right):
    left, right = vec(left), vec(right)
    h = vec([left[0], left[1], 0])
    if norm(h).sign() == 0:
        h = vec([right[0], right[1], 0])
    if norm(h).sign() == 0:
        h = vec([1, 0, 0])
    h = unit(h)
    xi = _half(c(h[0], -h[1]))
    common = rot(Z, xi)
    angles = tuple(_half(c(v[2], -dot(v, h))) for v in (left, right))
    l, r = (common @ rot(Y, z) for z in angles)
    return dict(left=l, right=r, meridian=h, xi=xi, real_rotation_circles=angles)


def signed_euler(g):
    z, w = g[0]
    az, aw = abs(z), abs(w)
    hz = z/az if az.sign() else c(1)
    hw = w/aw if aw.sign() else c(1)
    u = _half(hz*hw)
    return dict(u=u, v=hz*u.conjugate(), middle=mat([[az, aw], [-aw, az]]),
                upper_row_zero_branches=(not az.sign(), not aw.sign()))


def recover_center(circles, nL, mL, zL, nR, mR, zE, scalar_phases=None):
    """Exact source formulas (10.1)–(10.7) in matrix order."""
    if len(circles) not in (2, 4):
        raise ValueError("Two free circles or four balanced circles required")
    rt = sqrt(q(1, 2))
    j0 = c(rt, rt)
    s0, s1 = (_half(z) for z in circles[:2])
    p0, p1, p2 = j0.conjugate(), j0*(s0*s1).conjugate(), s0.conjugate()*s1
    first = common_meridian_bases(nL, nR)
    second = common_meridian_bases(mL, mR)
    def euler(b, z):
        return signed_euler(dag(b['left']) @ rot(Z, z) @ b['right'])
    eq, eb = euler(first, p1), euler(second, p2)
    f = rot(X, j0)
    L, R, mu = rot(Y, p0) @ f, dag(f), c(1)
    left_square = right_square = c(1)
    if scalar_phases is not None:
        u0, u1, v0, v1 = map(c, scalar_phases)
        mu = _half(u0*u1)
        L = rot(Z, u0*mu.conjugate()) @ L
        R = R @ rot(Z, mu*v0)
        left_square = u0*u1.conjugate()
        right_square = u0*u1*v0**2
    # These two extra ties are possible when scalar phases are special.
    # Left has |a+b|=|a-b| iff Im[(a+ib)^2]=0. Right has
    # |a|=|b| iff Re[(a+ib)^2]=0. Only exact singletons certify them.
    l_tag = 'L4' if left_square.imag.lo == left_square.imag.hi == 0 else 'L'
    r_tag = 'R4' if right_square.real.lo == right_square.real.hi == 0 else 'R'
    word = [
        dict(kind='local', gates=[L, first['left'], second['left']], _center_control=(L,l_tag)),
        dict(kind='tri', axes=(EZ, EZ), circles=(eq['u'], eb['u'], zL)),
        dict(kind='local', gates=[I2, eq['middle'], eb['middle']]),
        dict(kind='tri', axes=(EZ, EZ), circles=(eq['v'], eb['v'], zE)),
        dict(kind='local', gates=[R, dag(first['right']), dag(second['right'])], _center_control=(R,r_tag)),
    ]
    return dict(word_matrix_order=word, word=word, word_chronological=list(reversed(word)),
                spectator_q=first, spectator_b=second, p=(p0, p1, p2), mu=mu,
                euler_q=eq, euler_b=eb, interaction_count=2,
                identities=['10.1–2: unit circles on two common meridians',
                            '10.3–4: signed Euler factors including vanishing entries',
                            '10.5–7: linked phases, central control equal to I'])


def lower_word(word):
    """Choose either SU(2) eigenframe and cancel each adjacent inverse.
    Our final check is independent of the gauge and of rounding choices.
    """
    locals_, interactions = [], []
    def fuse(gates):
        if len(locals_) == len(interactions):
            locals_.append(list(gates))
        else:
            locals_[-1] = [a @ b for a,b in zip(locals_[-1],gates)]
    for entry in word:
        if entry['kind'] == 'local':
            fuse(entry['gates'])
        elif entry['kind'] == 'tri':
            a,b = map(basis, entry['axes'])
            fuse([I2,a,b])
            interactions.append(entry['circles'])
            fuse([I2,dag(a),dag(b)])
        else:
            raise ValueError("Unrecognized factor")
    return dict(local_layers=locals_[::-1], interaction_layers=interactions[::-1])
