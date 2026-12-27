"""Exact finite-selection CSD, signed left support and QIS66 v2 recovery.

The input is a selected algebraic point. The zero tests in the support
lemma are exact. The endpoint and spectator gauges precede the one and
only chart rounding. The packed word is then checked independently.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
from time import perf_counter

from author_qis.exact_scalar import Real, Complex, sqrt
from author_qis.exact_branch_bounds import bounds
from author_qis.exact_matrix import Matrix, eye, diag, hstack, block_diag, kron
from author_qis.exact_algebra import (
    X as PX, Y as PY, Z as PZ, I2, axis_to_su2, circle_sqrt, matrix_quat,
    pair_circle, quat_matrix, rotation, signed_kak, unit,
)
from author_qis.exact_selection import left_invariant
from author_qis.exact_left_recovery import finish_left
from author_qis.exact_right_recovery import prepare_right, finish_right
from author_qis.exact_center_recovery import balanced_center, recover_center
from author_qis.exact_ir import local, lower_word, native_matrix

_I = Complex(0, 1)
_I4 = eye(4)
_ZZ = kron(PZ, PZ)
_YY = kron(PY, PY)
_G = quat_matrix([Fraction(v, 2) for v in (1, -1, -1, 1)])


def _check(ok, name):
    if not ok:
        raise ArithmeticError('finite-selection identity failed: ' + name)


def _spectral_frame(H, H2):
    """Return descending eigenvalues and columns of H, assuming both odd moments vanish.

    Its eigenvalues are +/-sqrt(a), +/-sqrt(b), including coincidences.
    Spectral projectors are deflated by rank-one projectors. A diagonal
    pivot equals the squared norm of the corresponding projected basis vector.
    """
    total = Real(H2.trace()) / 2
    delta = Real((H2 @ H2).trace()) - total**2
    _check(delta >= 0, 'real squared eigenvalues')
    gap = sqrt(delta)
    a, b = (total + gap) / 2, (total - gap) / 2
    if b < 0 or a >= 1:
        raise ValueError('singular or invalid balanced section (need 0 <= b <= a < 1)')
    hi, lo = sqrt(a), sqrt(b)
    spectrum = (hi, lo, -lo, -hi)
    distinct = []
    for value in spectrum:
        if not distinct or value != distinct[-1]:
            distinct.append(value)
    columns = []
    for value in distinct:
        P = _I4
        for other in distinct:
            if other != value:
                P = P @ (H - other * _I4) / (value - other)
        count = spectrum.count(value)
        for k in range(4):
            if not count:
                break
            pivot = Real(P[k, k])
            if pivot.is_zero():
                continue
            _check(pivot > 0, 'positive projector pivot')
            col = P[:, k]
            columns.append(col / sqrt(pivot))
            count -= 1
            if count:
                P = P - (col @ col.H) / pivot
        _check(count == 0, 'complete eigenspace')
    return spectrum, hstack(*columns), (1 - a, 1 - b)


def _fourth(z):
    return circle_sqrt(circle_sqrt(z))


def csd(V, X, Y, *, verify_identities=False):
    """Exact CSD for a balanced compatible point with invertible K.

    V is an 8x8 nested array of Gaussian rational (real,imag) pairs, before
    determinant correction. X is an unnormalized real Bloch 3-vector, Y is
    the real output spinor (u,v), including u=0. Axis coordinates may be
    author_qis.exact_scalar.Real, Fraction or int. The phase correction is
    the largest-real-part eighth root, unique on the prescribed short arc.
    """
    V = Matrix([[Complex(re, im) for re, im in row] for row in V])
    if V.shape != (8, 8) or V.H @ V != eye(8):
        raise ValueError('V must be an exact 8 by 8 unitary')
    x, y = tuple(map(Real, X)), tuple(map(Real, Y))
    if len(x) != 3 or len(y) != 2:
        raise ValueError('need a Bloch 3-vector and a real spinor pair')
    ux = axis_to_su2(x)
    u, v = unit(y)
    uy = Matrix([[u, -v], [v, u]])
    # Urot is formed before multiplying by the correction g. Its observable
    # and relative factors are independent of this scalar.
    rotated = kron(uy.H, _I4) @ V @ kron(ux, _I4)
    W, D = rotated[:4, :4], rotated[:4, 4:]
    H = 2 * (W @ W.H) - _I4
    K = 2 * (rotated[4:, :4] @ W.H)
    H2 = H @ H
    if H.trace() != 0 or (H2 @ H).trace() != 0:
        raise ValueError('the two odd balance moments must vanish')
    eigenvalues, A0, (m, n) = _spectral_frame(H, H2)
    r = sqrt(m * n)
    s = m + n
    scale = r * sqrt(s + 2*r)
    numerator = (s + r - 1) * _I4 + H2
    polar_numerator = K @ numerator
    if left_invariant(polar_numerator).det() != 0:
        raise ValueError('the positive polar branch fails the left marker')
    R = polar_numerator / scale
    A1 = R @ A0
    circles = tuple(Complex(sqrt((1+t)/2), sqrt((1-t)/2)) for t in eigenvalues)
    Cinv = diag(1 / z.real for z in circles)
    Sinv = diag(1 / z.imag for z in circles)
    det_v = V.det()
    if det_v == -1:
        raise ValueError('ambiguous determinant correction outside the short arc')
    g = circle_sqrt(_fourth(det_v.conjugate()))

    # det R = det K/(mn), prod_j c_j = sqrt(mn)/4. Use correlated
    # phase choices so that the ratios do not involve det(A0).
    mu = _fourth(A0.det())
    nu = _fourth(K.det() / (m*n))
    tau = _fourth(4 * W.det() / r)
    phases = (mu, mu*nu, g*tau*mu.conjugate(), (mu*nu*g*tau).conjugate())
    Q0 = A0 * mu.conjugate()
    left_relative = R * nu.conjugate()
    Q1 = left_relative @ Q0
    Q2 = (Cinv @ Q0.H @ W) * tau.conjugate()
    Q3 = -(Sinv @ Q0.H @ D) * (nu * tau * g**2)
    # C*S = sqrt(I-H^2)/2 in the eigenbasis. The right KAK does not
    # require expanding products of eigenvector coordinates.
    right_phase = nu * tau**2 * g**2
    right_relative = (W.H @ numerator @ D) * (-2 * right_phase / scale)
    Q = (Q0, Q1, Q2, Q3)
    if verify_identities:
        _check(g**8 * det_v == 1, 'determinant correction')
        _check(H @ A0 == A0 @ diag(eigenvalues), 'spectral frame')
        _check(A1 == Q1 * phases[1], 'polar side')
        _check(R.H @ R == _I4, 'polar unitarity')
        _check(all(q.det() == 1 and q.H @ q == _I4 for q in Q), 'SU(4) blocks')
        _check(right_relative == Q2.H @ Q3, 'right relative')
        _check(phases[0]*phases[1]*phases[2]*phases[3] == 1, 'phase linkage')
        _check(all(circles[j] == _I*circles[3-j].conjugate() for j in (0, 1)),
               'complementary angle order')
        raw = tuple(q*z for q, z in zip(Q, phases))
        recon = block_diag(*raw[:2]) @ balanced_center(circles) @ block_diag(*raw[2:])
        _check(recon == rotated*g, 'full phase-sensitive CSD')
    return dict(Q=Q, phases=phases, ux=ux, uy=uy, circles=circles,
                exact_left_relative=R, left_relative=left_relative,
                right_relative=right_relative, correction=g, eigenvalues=eigenvalues)


def _support(kak):
    """Return beta, v and the first exact witness in Lemma 7.1."""
    R2, L2 = kak['R2'], kak['L2']
    q = matrix_quat(R2 @ L2, known_quaternion=True)
    for k, j in enumerate((2, 3, 0, 1)):
        if q[k] == 0:
            v = Matrix([int(i == j) for i in range(4)])
            return v, v, dict(kind='quaternion', coordinate=k, support=[j])
    E = (I2, _I*PX, _I*PY, _I*PZ)
    ell = [matrix_quat(L2 @ e @ R2.conjugate(), known_quaternion=True)[2] for e in E]
    supports = {(0, 1): ((0, 3), (1, 2)),
                (0, 2): ((1, 3), (0, 2)),
                (1, 2): ((0, 1), (2, 3))}
    zs = kak['circles']
    for i, j in combinations(range(3), 2):
        for k in range(4):
            for sign in (1, -1):
                if zs[i] != _I**k * (zs[j] if sign == 1 else zs[j].conjugate()):
                    continue
                u, w = supports[i, j][k % 2]
                v = Matrix(4, 1)
                if ell[u] == ell[w] == 0:
                    v[u] = 1
                else:
                    v[u], v[w] = ell[w], -ell[u]
                    v = unit(v)
                beta = v.copy()
                beta[w] = sign * v[w]
                return beta, v, dict(kind='circle', pair=[i, j], quarter_turn=k,
                                     sign=sign, support=[u, w])
    raise ArithmeticError('no signed support for an exact zero marker')


def prepare_left_exact(selected, *, verify_identities=False, progress=None):
    """Section 7.1 without editing either block, including zero Cartan weights."""
    Q0, Q1 = selected['Q'][:2]
    kak = signed_kak(selected['left_relative'], known_special_unitary=True,
                     verify_identities=verify_identities, progress=progress)
    beta, v, witness = _support(kak)
    F0 = kak['L1'] @ quat_matrix(beta) @ kak['R1'].conjugate()
    F1 = kak['L2'] @ quat_matrix(v) @ kak['R2'].conjugate()
    K = _YY @ Q0.T @ kron(F0, F1).H @ Q1
    zV = circle_sqrt(pair_circle((_ZZ @ K).trace().imag, K.trace().real))
    V = rotation(_ZZ, zV)
    Kstar = V @ K @ V
    if verify_identities:
        _check(F1.T == F1, 'symmetric spectator')
        _check(_YY @ K.T @ _YY == K, 'spin symmetry')
        _check(Kstar.trace().real == 0, 'shared diagonal rotation')
    return dict(Q0=Q0, Q1=Q1, F0=F0, F1=F1, zV=zV, V=V, Kstar=Kstar, support=witness)


def _center(sel, L, R, *, verify_identities=False):
    if sel['eigenvalues'][0] != 0:
        return recover_center(sel['circles'], L['n_L'], L['m_L'], L['zL'],
                              R['n_R'], R['m_R'], R['zE'],
                              scalar_phases=sel['phases'], verify_identities=verify_identities)
    # H=0 gives CSD angles pi/4 throughout. The middle factor then acts
    # only on wire 1. It commutes with both spectator rotations, so we
    # can retain their native axes and avoid a singular signed Euler chart.
    u0, u1, v0, _ = sel['phases']
    mu = circle_sqrt(u0 * u1)
    J = (1 + _I) / sqrt(2)
    f = rotation(PX, J)
    left = rotation(PZ, u0*mu.conjugate()) @ rotation(PY, J.conjugate()) @ f
    right = f.H @ rotation(PZ, mu*v0)
    return dict(word_matrix_order=[
        local(left),
        dict(kind='tri', axes=(L['n_L'], L['m_L']), circles=(Complex(1), Complex(1), L['zL'])),
        local(),
        dict(kind='tri', axes=(R['n_R'], R['m_R']), circles=(Complex(1), Complex(1), R['zE'])),
        local(right),
    ])


def _nearest(x, n):
    """Round n*x to nearest, ties away from zero, on an exact real chart."""
    # Avoid computing the exact floor of a large algebraic expression when
    # its enclosure lies in a single open rounding cell. Only a possible
    # half-integer tie requires the exact order decision.
    lo, hi = bounds(x, n.bit_length() + 8)
    a, b = n * lo, n * hi
    k = round(a)
    if 2*k - 1 < 2*a and 2*b < 2*k + 1:
        return k
    mid = 2*(a.numerator // a.denominator) + 1
    if mid < 2*a:
        mid += 2
    _check(2*a <= mid <= 2*b and b-a < 1, 'one nearest-integer boundary')
    side = (2*n*x - mid).sign()
    return (mid // 2) + int(side > 0 or (side == 0 and mid > 0))


def _pack_exact(native, p):
    """Section 10.1 with the v2 scale. Keep all signs, including A circles."""
    from packet_v2 import pack_fields
    ks = native['local_layers']
    edges = native['interaction_layers']
    _check(len(ks) == 9 and len(edges) == 8 and
           all(len(layer) == 3 for layer in (*ks, *edges)), 'word shape')
    n = (1 << (p + 8)) - 1
    sign, fields = 0, []

    def push(coordinates):
        nonlocal sign
        v = tuple(map(Real, coordinates))
        lo, hi = bounds(v[0], n.bit_length() + 4)
        if len(v) == 2 and lo <= 0 <= hi:
            # Both charts give exactly the same decoded unitary here.
            # |a| <= 1/(16n) on the circle (a,b), so for either choice
            # of sign, ||b|/(1 +/- a) - 1| <= 2|a| < 1/(2n). Both
            # nearest integers are endpoints. Decoding +n or -n gives
            # exactly +/-i and a chart flip cancels in the parity gate.
            # Choose the unflipped chart, even at algebraic a = 0.
            _check(max(-lo, hi) * (16*n) <= 1, 'equatorial chart')
            fields.append(n if v[1].sign() > 0 else -n)
            return
        if hi < 0 or (lo < 0 and v[0].sign() < 0):
            sign ^= 1
            v = tuple(-x for x in v)
        fields.extend(_nearest(x / (1 + v[0]), n) for x in v[1:])

    def quaternion(g):
        return tuple(matrix_quat(g, known_quaternion=True))

    # K3 = G Z_R and K5 = Z_L G. Move the diagonal factors through the
    # outer triples. All other internal control gates are exactly identity.
    _check(all(ks[k][0] == I2 for k in (1, 2, 4, 6, 7)), 'internal control')
    right, left = _G.H @ ks[3][0], ks[5][0] @ _G.H
    _check(right[0, 1] == left[0, 1] == 0, 'diagonal control transport')
    push(quaternion(right @ ks[0][0]))
    push(quaternion(ks[8][0] @ left))

    for wire in (1, 2):
        carry = I2
        for layer in ks[:8]:
            gate = layer[wire] @ carry
            z = gate[0, 0]
            # pair_circle maps a vanishing upper-left entry to 1.
            phase = pair_circle(z.real, z.imag)
            carry = diag([phase, phase.conjugate()])
            push(quaternion(carry.H @ gate)[:3])
        push(quaternion(ks[8][wire] @ carry))

    for layer, row in enumerate(edges, 1):
        for edge, z in enumerate(row):
            if (layer, edge) in ((3, 1), (7, 0)):
                _check(z == 1, 'fixed edge')
            else:
                push((z.real, z.imag))
    _check(len(fields) == 66, 'chart dimension')
    return pack_fields(sign, fields, p)


def compile_selected(target, epsilon, V, X, Y, radius=0, *, progress=None,
                     verify_identities=False):
    """Compile the selected witness only, with mandatory independent verification.

    No invocation of the old axis selector or any proposal path. Return
    (packet bytes, JSON-compatible verification diagnostics). Target is the
    original rational oracle response, not the perturbed selection matrix.
    """
    from qis_v2 import rat, validate, verify
    start = perf_counter()
    p = validate(target, epsilon, radius)
    eps = rat(epsilon)
    stages = {}

    def step(name, fn, *args, **kwargs):
        if progress:
            progress(name + '_started', {})
        then = perf_counter()
        result = fn(*args, **kwargs)
        stages[name] = perf_counter() - then
        if progress:
            progress(name + '_completed', dict(seconds=stages[name]))
        return result

    opts = dict(verify_identities=verify_identities, progress=progress)
    sel = step('csd', csd, V, X, Y, verify_identities=verify_identities)
    lp = step('left_preparation', prepare_left_exact, sel, **opts)
    rp = step('right_preparation', prepare_right, *sel['Q'][2:], lp['zV'],
              epsilon=eps, p=p, initial_relative=sel['right_relative'], **opts)
    L = step('left_finalization', finish_left, lp, rp['m_R'], **opts)
    R = step('right_finalization', finish_right, rp, L['n_L'], **opts)
    center = step('center', _center, sel, L, R, verify_identities=verify_identities)
    word = ([local(sel['uy'])] + L['word_matrix_order'] + center['word_matrix_order']
            + R['word_matrix_order'] + [local(sel['ux'].H)])
    native = step('fusion', lower_word, word)
    _check(len(native['interaction_layers']) == 8, '3 + 2 + 3 interactions')
    if verify_identities:
        u0, u1, v0, v1 = sel['phases']
        adjusted = (kron(sel['uy'], _I4) @ block_diag(u0*L['Q0'], u1*L['Q1'])
                    @ balanced_center(sel['circles']) @ block_diag(v0*R['Q2'], v1*R['Q3'])
                    @ kron(sel['ux'].H, _I4))
        _check(native_matrix(native) == adjusted, 'full exact word')
    blob = step('rounding', _pack_exact, native, p)
    info = step('integer_verification', verify, blob, target, eps, radius)
    _check(info['passed'], 'independent packet verification')
    info.update(route='finite_exact_no_left_edit', left_support=lp['support'],
                right_root_kind=R['root_witness']['kind'], stage_seconds=stages,
                right_degree=R['root_witness']['degree_at_most'],
                rounding='single_algebraic', csd_count=1,
                recovery_seconds=perf_counter() - start)
    return blob, info
