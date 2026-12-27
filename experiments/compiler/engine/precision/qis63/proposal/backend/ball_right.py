"""Outward evaluation of v17 §§8–9 for the regular right-block case.

The source has several exact-expression accelerators. Here the same rotations,
sectors, and trace rows are evaluated directly as small matrices. All scalar
decisions require a proved sign, including the polynomial endpoint tests.
The caller supplies enclosures of the selected SU(4) blocks and unit zV.
"""
from balls import *
from ball_kak import signed_kak
from ball_path import first_root


def _quat_mul(a, b):
    xyz = b[1:] * a[0] + a[1:] * b[0] - cross(a[1:], b[1:])
    return vec([a[0]*b[0]-dot(a[1:], b[1:]), *xyz])


def _quat_root(a):
    nv2 = 1 - a[0]*a[0]
    if nv2.sign() == 0:
        n = vec([0, 0, 1])
        z = c(1) if a[0].sign() > 0 else I
    else:
        nv = sqrt(nv2)
        n = a[1:] / nv
        z = circle_sqrt(c(a[0], nv))
    return rot(axis(n), z), n, z


def _perpendicular(n):
    k = min(range(3), key=lambda j: n[j]**2)
    return unit(cross(n, vec([int(j == k) for j in range(3)])))


def _pair_rotation(a, b, z):
    return rot(kron(axis(a), axis(b)), z)


def _pauli_expansion_first(h):
    return [sum((h[2*i:2*i+2, 2*j:2*j+2] * p[j, i]
                 for i in range(2) for j in range(2)))/2 for p in (I2, *P)]


def _sector_second(h, m, sign):
    proj = (I2 + axis(m)*sign)/2
    return sum((h[b::2, d::2] * proj[d, b]
                for b in range(2) for d in range(2)))


def _local_vector(h):
    return vec([tr(kron(sigma, I2) @ h).real/4 for sigma in P])


def _conjugator(v0, v1, erow):
    # The linked determinant roots and equal trace give both SU(2) vectors
    # the same squared length. Apply exactly the projection of §9.2.
    r2 = 1 - v0[0]*v0[0]
    if r2.sign() == 0:
        uq = vq = vec([0, 0, 0, 1])
    else:
        r = sqrt(r2)
        uq = vec([0, *(v0[1:]/r)])
        vq = vec([0, *(v1[1:]/r)])

    def project(a):
        return (a - _quat_mul(_quat_mul(vq, a), uq))/2

    projected = project(erow)
    n2 = dot(erow, projected)
    if n2.sign() != 0:
        return _quat_mul(vq, projected) / sqrt(n2), 'nonzero_projected_trace_row'
    cols = [project(vec([int(k == j) for k in range(4)])) for j in range(4)]
    col = max(range(4), key=lambda j: cols[j][j])
    return cols[col] / sqrt(cols[col][col]), 'trace_row_orthogonal_projection_column'


# Coefficient formulas from author_qis/exact_right_recovery.py, ascending order.
def _padd(a, b):
    c = [q(0)] * max(len(a), len(b))
    for i, x in enumerate(a): c[i] += x
    for i, x in enumerate(b): c[i] += x
    return c


def _pscale(a, s): return [s * x for x in a]


def _pmul(a, b):
    c = [q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i + j] += x * y
    return c


def _pval(a, x):
    z = q(0)
    for c in reversed(a): z = z * x + c
    return z


def select_axis_root(polynomials):
    """v17 §8.4. Test the three path endpoints before ordering segments."""
    if len(polynomials) != 2:
        raise ValueError('two path polynomials required')
    signs = []
    for segment, u in ((0, q(0)), (0, q(1)), (1, q(1))):
        sign = _pval(polynomials[segment], u).sign()
        signs.append(sign)
        if sign == 0:
            return segment, u, dict(kind='exact_endpoint_zero', segment=segment,
                                    endpoint_signs=signs)
    for segment, coeffs in enumerate(polynomials):
        if _pval(coeffs, q(0)).sign() * _pval(coeffs, q(1)).sign() < 0:
            u, proof = first_root(coeffs, with_evidence=True)
            if u is None or u.lo <= 0 or u.hi >= (1 << BITS):
                raise Unresolved('No certified interior root for right axis path')
            return segment, u, dict(kind='exact_smallest_root', segment=segment,
                                    endpoint_signs=signs, isolation=proof)
    raise Unresolved('No sign-changing segment for the right axis path')


def _align(hreg, h, pprime, quaternion):
    """Eqs. 9.1–9.5. Use the literal unitary matrices to read sector blocks."""
    correction = sum(h[k+1]*pprime[k] for k in range(3))
    gplus, gminus = [axis_of(dag(b) @ b) for b in (h[0]+correction, h[0]-correction)]
    gram_norm = norm(gplus)
    a = gplus / gram_norm
    b = gminus / gram_norm  # Equal Gram spectra of the two diagonal blocks.
    nv2 = dot(quaternion[1:], quaternion[1:])
    if nv2.sign() != 0:
        nv = sqrt(nv2)
        qprime = quaternion[1:] / nv
        zv = circle_sqrt(c(quaternion[0], -nv)/norm(quaternion))
    else:
        diff = gplus-gminus
        qprime = (_perpendicular(diff) if dot(diff, diff).sign() != 0
                  else vec([0, 0, 1]))
        zv = c(1)
    Rv = rot(axis(qprime), zv)
    # The source root makes qprime orthogonal to gplus - gminus.
    # The common rotation by Rv.H leaves these dot and triple products fixed.
    projection = dot(a, qprime)
    projected_n2 = 1 - projection**2
    if projected_n2.sign() == 0:
        zd = c(1)
    else:
        zd4 = c(dot(a, b)-projection**2, -dot(qprime, cross(a, b))) / projected_n2
        zd = circle_sqrt(circle_sqrt(zd4))
    halfway = rot(axis(qprime), zd) @ dag(Rv)
    m = axis_of(halfway @ axis(a) @ dag(halfway))
    T = kron(I2, Rv)
    Ed = _pair_rotation(pprime, qprime, zd)
    aligned = Ed @ T @ hreg @ T @ dag(Ed)
    Uplus, Uminus = [_sector_second(aligned, m, sign) for sign in (1, -1)]
    w = circle_sqrt(det(Uplus))
    qp, qm = quat(Uplus*w.conjugate()), quat(Uminus*w)
    zu = circle_sqrt(pair(dot(pprime, qp[1:]-qm[1:]), qp[0]-qm[0]))
    Ru = rot(axis(pprime), zu)
    Z0 = kron(Ru, Rv)
    v0, v1 = [quat(Ru @ qmat(u) @ Ru) for u in (qp, qm)]
    return qprime, m, zv, zd, zu, w, v0, v1, Ed, Z0


def _outer(D, zV, V, m, w, v0, v1, Ed, Z0):
    """Eqs. 9.6–9.14. Preserve the full outer KAK matrix, including phases."""
    C0 = Ed @ dag(Z0) @ dag(D)
    yy, zz = kron(P[1], P[1]), kron(P[2], P[2])
    flipped = yy @ C0.T @ yy

    def trace_row(t):
        return vec([tr(t).imag] + [tr(kron(sigma, axis(m)) @ t).real for sigma in P])

    zV2 = zV*zV
    erow = (trace_row(C0 @ flipped)*zV2.real +
            trace_row((C0 @ zz @ flipped)*I)*zV2.imag)
    qconj, branch = _conjugator(v0, v1, erow)
    qroot, n, zgamma = _quat_root(qconj)
    qt = quat(qroot @ qmat(v0) @ dag(qroot))
    zalpha = circle_sqrt(pair(dot(n, qt[1:]), qt[0]))
    zbeta = circle_sqrt(w.conjugate())
    qa = rot(axis(n), zalpha)
    h0 = quat(qa @ qmat(qt) @ qa)[1:]
    D0 = _pair_rotation(n, m, zgamma)
    Z1 = kron(qa, rot(axis(m), zbeta))
    # §9.2 gives erow.qconj=0. Hence Im tr(spin(Pminus.H))=0.
    # The full matrix includes the known local left factor of v17.
    minus_dagger = dag(Z1) @ D0 @ C0 @ V
    outer = signed_kak(minus_dagger, known_real_spin_trace=True)
    missing = outer['missing']
    # The left correction (i sigma_missing)^k commutes with sigma_missing.
    L = outer['L1']
    r = axis_of(L @ P[missing] @ dag(L))
    zt2 = pair(dot(h0, cross(n, r)), dot(h0, r))
    zt = circle_sqrt(zt2)
    hc = dot(n, h0)*zt2.imag
    vs = h0 + n*((zt2.real-1)*dot(n, h0))
    Wt = dag(minus_dagger) @ kron(rot(axis(n), zt.conjugate()), I2)
    vsnorm = norm(vs)
    if vsnorm.sign() != 0:
        input_axis = vs/vsnorm
    else:
        Rt = rot(axis(n), zt)
        input_axis = axis_of(Rt @ axis(_perpendicular(r)) @ dag(Rt))
    info = dict(outer_kak=outer['witness'], missing=missing, kroot=outer['kroot'],
                conjugator_branch=branch)
    return dict(n=n, zalpha=zalpha, zbeta=zbeta, zgamma=zgamma, zt=zt, hc=hc,
                vsnorm=vsnorm, Wt=Wt, input_axis=input_axis), info


def finish_right(state, n_L):
    a = state['internal']
    nL = unit(vec(n_L))
    d, v, w, mR = a['d'], a['localv'], a['corrw'], state['m_R']
    if dot(w, w).sign() != 0:
        normal = cross(vec([0, 0, 1]), nL)
        intersection = cross(normal, d)
        if dot(normal, normal).sign() == 0 or dot(intersection, intersection).sign() == 0:
            nR = _perpendicular(d)
        else:
            nR = unit(intersection)
        ell = dot(d, cross(nR, v))
        zE = circle_sqrt(pair(-ell, norm(w)))
        ER = _pair_rotation(nR, mR, zE)
    else:
        nR, zE, ER = nL, c(1), eye(4)
    an = _local_vector(dag(ER) @ a['observable'] @ ER)
    zs = circle_sqrt(c(a['hc'], -a['vsnorm']))
    Ba, Bv = basis(an), basis(a['input_axis'])
    F = kron(dag(Ba) @ rot(axis(an), zs), I2) @ dag(ER) @ a['Wt'] @ kron(Bv, I2)
    Fp, Fm = F[:2, :2], F[2:, 2:]
    zeta = circle_sqrt(det(Fp))
    vp, vm = Fp*zeta.conjugate(), Fm*zeta
    J, bn, zz = _quat_root(quat(vp @ dag(vm)))
    k1, k2 = rot(axis(an), zeta) @ Ba @ dag(Bv), dag(J) @ vp
    word = [
        dict(kind='tri', axes=(an, bn), circles=(zs, c(1), zz), source='9.24 outer'),
        dict(kind='local', gates=[I2, k1, k2], source='9.23 outer local tensor'),
        dict(kind='tri', axes=(a['n'], a['m']),
             circles=(a['zalpha']*a['zt'].conjugate(), a['zbeta'], a['zgamma']),
             source='9.24 middle'),
        dict(kind='tri', axes=(a['pprime'], a['qprime']),
             circles=(a['zu'], a['zv'], a['zd']), source='9.24 inner')]
    return dict(n_R=nR, m_R=mR, zE=zE, E_R=ER, Q2=state['Q2'], Q3=state['Q3'],
                word_matrix_order=word, witness=state['witness'])
