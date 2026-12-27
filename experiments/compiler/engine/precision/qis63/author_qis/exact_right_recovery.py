"""Exact algebraic RIGHT recovery, manuscript §§8–9.

The sixteen prescribed Cartan candidates and quaternion-coordinate clamp are
kept literally.  The cubic coefficients are exact; endpoint decisions,
root multiplicities, zero branches, and fourth-root removal use exact predicates.
There is no coefficient threshold, root merging, circuit fit, or retry schedule.

Public staging matches the multiprecision reference:
    prepare_right(Q2, Q3, zV, epsilon=..., p=None, initial_kak=None)
    finish_right(state, n_L)
The original lower block Q3 is retained, and Q2 is changed only by the explicitly
bounded §8.1 regularization.  Matrix-order words act from right to left.
"""
from __future__ import annotations
from fractions import Fraction

from .exact_scalar import (Real, Complex, sqrt, sqrt_nonnegative, real_roots,
    real_from_identity, canonicalize, is_polynomial_root, root_membership_witness)
from .exact_matrix import Matrix, compact_matrix
from .exact_rebinding import RootFieldRebinder
from .exact_interval import certified_real_sign
from .exact_joint import JointRealField,joint_midpoint_axis
from .exact_sectors import joint_source_sector_rotations
from .exact_sector_tail import source_quaternion_tail,export_quaternion_tail
from .exact_inner_product import source_inner_minus
from .exact_positive_action import source_positive_action
from .exact_outer_core import prepare_outer_core_from_positive_action,export_outer_core
from .exact_outer_product import source_outer_symmetric_product
from .exact_algebra import (I, I2, X, Y, Z, PAULI, eye, zeros, as_matrix,
    trace, frob, frob_squared, kron, dot, cross, unit, quat_matrix, matrix_quat,
    quat_mul, pauli_axis, axis_from_matrix, circle, circle_sqrt, pair_circle,
    axis_to_su2, rotation, tri_matrix, block_diag, signed_kak,
    signed_kak_left_factored, real, imag, conj,
    _entries, _first_largest, _magic_basis_transform)


class ExactRightRecoveryError(ArithmeticError):
    """An exact premise or source identity failed; no circuit is accepted."""


RightRecoveryError = ExactRightRecoveryError


def _notify(progress, event, **data):
    if progress is not None:
        progress('right_' + event, data)


def _m(a): return as_matrix(a)
def _H(a): return _m(a).H
def _tr(a): return trace(a)
def _fr(a): return frob(a)
def _v(a): return [real(x) for x in _entries(a)]
def _dot(a, b): return real(dot(a, b))
def _norm2(a): return sum((x * x for x in _v(a)), Real(0))
def _norm(a): return sqrt_nonnegative(_norm2(a), identity='sum of real coordinate squares')
def _cross(a, b): return _v(cross(a, b))
def _scale(a, s): return [s * x for x in a]
def _add(a, b): return [x + y for x, y in zip(a, b)]
def _unit(a): return _v(unit(a))
def _kron(a, b): return kron(a, b)
def _axis(a): return pauli_axis(a)
def _qmat(q): return quat_matrix(q)
def _quat(a): return _v(matrix_quat(a, known_quaternion=True))
def _qmul(a, b): return _v(quat_mul(a, b))
def _circle(z): return circle(z)
def _sqrt_circle(z): return circle_sqrt(z)
def _pair_circle(x, y): return pair_circle(x, y)
def _rotation(axis, z): return rotation(_axis(axis), z)
def _pair_rotation(a, b, z): return rotation(kron(_axis(a), _axis(b)), z)
def _axis_to_su2(n): return axis_to_su2(n, known_unit=True)
def _bloch(h): return _v(axis_from_matrix(h, known_hermitian=True))


def _adjoint_axis(u, n):
    """Exact quaternion adjoint, avoiding dense complex cancellation."""
    q = _quat(u)
    w, v = q[0], q[1:]
    return _add(_add(_scale(n, 2 * w * w - 1),
                     _scale(v, 2 * _dot(v, n))),
                _scale(_cross(v, n), -2 * w))


def _rotate_axis(axis, z, vector, squared_circle=None):
    """Bloch action of R_axis(z), using its doubled circle directly."""
    z2 = z * z if squared_circle is None else squared_circle
    c, s = real(z2), imag(z2)
    return _add(_add(_scale(vector, c),
                     _scale(axis, (1 - c) * _dot(axis, vector))),
                _scale(_cross(axis, vector), -s))


def _projected_gram_circle(first, second, axis, verify_identities=True):
    """Equation 9.2 from unrotated unit Gram axes and its exact zero branch.

    A common rotation around ``axis`` preserves both projected dot products
    and the oriented triple product. Thus the rotated projections in the
    source have squared norm 1-(first dot axis)^2, mutual dot product
    first dot second-(first dot axis)*(second dot axis), and triple product
    axis dot(first cross second). The original degree-seven root establishes
    that the two projection lengths are equal; debug mode also checks it.
    """
    first, second, axis = _v(first), _v(second), _v(axis)
    aq, bq = _dot(first, axis), _dot(second, axis)
    projected_norm_squared = 1 - aq * aq
    if verify_identities and projected_norm_squared != 1 - bq * bq:
        raise ExactRightRecoveryError('projected sector axes have unequal exact lengths')
    if projected_norm_squared == 0:
        return Complex(1), projected_norm_squared
    zdfour = Complex(_dot(first, second) - aq * bq,
                     -_dot(axis, _cross(first, second))) / projected_norm_squared
    return zdfour, projected_norm_squared


def _homogeneous_projected_gram_circle(first, second, raw_axis,
        gram_norm_squared=None, axis_norm_squared=None, verify_identities=True,
        common_projection_from_root=False, return_invariants=False):
    """Equation9.2 before either common Gram or axis normalization.

    Let G=||g+||^2=||g-||^2, B=||b||^2, A=g+ dot b, C=g- dot b.
    For D=G*B-A^2>0 the selected circle has real part
    (B*(g+ dot g-)-A*C)/D and imaginary part
    -sqrt(B)*(b dot(g+ cross g-))/D. These are the normalized source
    dot/cross invariants with their common positive factors canceled.
    The returned D is a homogeneous zero test, not a normalized squared norm.
    """
    first, second, raw_axis = _v(first), _v(second), _v(raw_axis)
    G = _norm2(first) if gram_norm_squared is None else Real(gram_norm_squared)
    B = _norm2(raw_axis) if axis_norm_squared is None else Real(axis_norm_squared)
    if G == 0 or B == 0:
        raise ExactRightRecoveryError('homogeneous Gram circle requires nonzero raw directions')
    if verify_identities and _norm2(second) != G:
        raise ExactRightRecoveryError('raw Gram vectors have unequal exact norms')
    same=all(x==y for x,y in zip(first,second))
    opposite=False if same else all(x==-y for x,y in zip(first,second))
    # g+−g−=M p and the selected original polynomial give A=C. Combined
    # with exactly opposite Gram vectors this proves A=C=0 directly.
    if common_projection_from_root and opposite:
        A=C=Real(0)
    else:
        A=_dot(first,raw_axis)
        C=A if common_projection_from_root else _dot(second,raw_axis)
    if verify_identities and common_projection_from_root and _dot(first,raw_axis)!=_dot(second,raw_axis):
        raise ExactRightRecoveryError('original root equation did not give equal Gram projections')
    D = G * B - A * A
    if verify_identities and D != G * B - C * C:
        raise ExactRightRecoveryError('raw Gram projections have unequal exact lengths')
    def result(z):
        value=(z,D)
        if return_invariants:
            value+=({'A':A,'B':B,'G':G,'D':D,'same':same,'opposite':opposite,
                     'common_projection_from_root':bool(common_projection_from_root)},)
        return value
    if D == 0:
        return result(Complex(1))
    # Exact common/opposite directions settle the unit-circle pole before
    # expanding quotients that are known to cancel to the same value.
    if same:
        return result(Complex(1))
    if opposite:
        return result(Complex(-1))
    real_numerator = B * _dot(first, second) - A * C
    imaginary_numerator = -sqrt_nonnegative(B,
            identity='positive raw quaternion vector squared norm') * _dot(raw_axis, _cross(first, second))
    return result(Complex(real_numerator, imaginary_numerator) / D)


def _midpoint_common_axis(first,second,raw_Q,gram_norm,Q_norm,zd2,invariants):
    """The same common axis m through raw midpoint and quaternion identities.

    The source root gives q.a=q.b=k. With c=Re(zd2)>=0, the selected
    h=Ad_Rq(zd)(a) is (a+b)/(2c)+(1-1/c)kq when c>0, and kq-q×a
    at c=0. Applying the source inverse-v rotation uses raw Q and cancels its
    vector-axis norm. In the frequent antipodal pole k=0, this reduces to
    m=-(B*g+ + Q0*(Qv×g+))/(||Q||*sqrt(BG)).
    """
    first,second,Q=_v(first),_v(second),_v(raw_Q)
    A,B,G=invariants['A'],invariants['B'],invariants['G']
    qv=Q[1:];c=real(zd2)
    if not invariants.get('common_projection_from_root'):
        raise ValueError('Midpoint evaluation requires the exact common-projection source premise')
    if c==0 and A==0:
        common=sqrt_nonnegative(B*G,identity='positive product of raw Gram and quaternion vector norms')
        numerator=_add(_scale(first,B),_scale(_cross(qv,first),Q[0]))
        return _scale(numerator,-1/(Q_norm*common))
    if c==1:
        halfway=_scale(first,1/gram_norm)
    elif c==0:
        common=sqrt_nonnegative(B*G,identity='positive product of raw Gram and quaternion vector norms')
        halfway=_add(_scale(qv,A/(gram_norm*B)),_scale(_cross(qv,first),-1/common))
    else:
        numerator=_add(_scale(_add(first,second),B),_scale(qv,2*(c-1)*A))
        halfway=_scale(numerator,1/(2*c*gram_norm*B))
    # q dot h=k, hence Qv dot h=A/||g+||. No expanded dot of h is needed.
    numerator=_add(_add(_scale(halfway,Q[0]),_scale(_cross(qv,halfway),-1)),
                   _scale(qv,A/(gram_norm*(Q_norm+Q[0]))))
    return _scale(numerator,1/Q_norm)


def _sandwich_quaternion(axis, z, q, squared_circle=None):
    """Exact coordinates of R_axis(z) q R_axis(z), using z squared."""
    z2 = z * z if squared_circle is None else squared_circle
    c, s = real(z2), imag(z2)
    reading = _dot(axis, q[1:])
    scalar = c * q[0] - s * reading
    vector = _add(q[1:], _scale(axis, s * q[0] - (1 - c) * reading))
    return [scalar] + vector


def _inverse_root_sandwich(root_parent, value):
    """R_v f R_v from the source quaternion rQ, with no axis norm root.

    Away from the central -I case, R_v is the selected square root of rQ.H.
    At either central quaternion the source chooses R_v=I; the +I case is
    already covered by the formula and the -I case is explicit.
    """
    q, f = _v(root_parent), _v(value)
    if q[0] == -1:
        return f
    reading = _dot(q[1:], f[1:])
    return [q[0] * f[0] + reading] + _add(f[1:],
                _scale(q[1:], -(f[0] + reading / (1 + q[0]))))


def _aligned_sector_coordinates(e, f_transformed, coefficients, pprime, qprime, m, zd2):
    """Two sector blocks as complex quaternion coefficients, without 4x4 mixing.

    The four terms of H'=sum c_i E_i tensor F_i are conjugated by Ed using
    its defining doubled circle. For a quaternion F, tr(Pi_s F)=f0+i*s*m.fv.
    All pair-Pauli products and the partial traces are therefore two-dimensional
    quaternion operations. The returned coefficients need not be real until
    the source's linked determinant phases are removed.
    """
    p, q, m = _v(pprime), _v(qprime), _v(m)
    ppure, qpure = [Real(0)] + p, [Real(0)] + q
    c, s = real(zd2), imag(zd2)
    first_weight, second_weight = (1 + c) / 2, (1 - c) / 2
    result = [[Complex(0) for _ in range(4)] for _ in range(2)]
    for ei, fi, ci in zip(e, f_transformed, coefficients):
        ei, fi = _v(ei), _v(fi)
        eref = [ei[0]] + _add(_scale(p, 2 * _dot(p, ei[1:])), _scale(ei[1:], -1))
        fref = [fi[0]] + _add(_scale(q, 2 * _dot(q, fi[1:])), _scale(fi[1:], -1))
        pe, ep = _qmul(ppure, ei), _qmul(ei, ppure)
        qf, fq = _qmul(qpure, fi), _qmul(fi, qpure)
        readings = [_dot(m, v[1:]) for v in (fi, fref, qf, fq)]
        for index, sign in enumerate((1, -1)):
            tf, tfref, tqf, tfq = [Complex(v[0], sign * reading)
                for v, reading in zip((fi, fref, qf, fq), readings)]
            weights = (ci * first_weight * tf, ci * second_weight * tfref,
                       -I * ci * s * tqf / 2, I * ci * s * tfq / 2)
            for j in range(4):
                result[index][j] += sum((weight * value[j]
                    for weight, value in zip(weights, (ei, eref, pe, ep))), Complex(0))
    return result[0], result[1]


def _conjugate_quaternion(axis, z, q, squared_circle=None):
    """Exact coordinates of R_axis(z) q R_axis(z) dagger."""
    return [q[0]] + _rotate_axis(axis, z, q[1:], squared_circle=squared_circle)


def _conjugate_by_square_root(q, vector_quaternion):
    """Ad_(sqrt(q)) without introducing a normalized quaternion vector.

    The q=-1 pole uses exactly the prescribed +iZ square root. Otherwise
    q_v*q_v^T/(1+q_0) is the same half-angle expression after cancellation.
    """
    q, value = _v(q), _v(vector_quaternion)
    if q[0] == -1:
        axis = [Real(0), Real(0), Real(1)]
        vector = _add(_scale(value[1:], -1), _scale(axis, 2 * _dot(axis, value[1:])))
    else:
        vector = _add(_add(_scale(value[1:], q[0]),
                           _scale(q[1:], _dot(q[1:], value[1:]) / (1 + q[0]))),
                      _scale(_cross(q[1:], value[1:]), -1))
    return [value[0]] + vector


def _trace_cancel_rotation(raw_axis, raw_norm_squared, fallback_axis, value):
    """Source z_alpha and its quaternion with common-axis radicals canceled.

    For positive r, pair((a/r) dot v, w) equals pair(a dot v,r*w).
    The quaternion vector then uses sin(alpha)/r =
    w/(2*sqrt((a dot v)^2+r^2*w^2)*cos(alpha)).
    Every exceptional zero and the selected principal half-root is retained.
    """
    raw_axis, fallback_axis, value = _v(raw_axis), _v(fallback_axis), _v(value)
    r2 = Real(raw_norm_squared)
    if r2 == 0:
        z2 = _pair_circle(_dot(fallback_axis, value[1:]), value[0])
        z = _sqrt_circle(z2)
        return z, z2, [real(z)] + _scale(fallback_axis, imag(z))
    r = sqrt_nonnegative(r2, identity='nonzero quaternion vector squared norm')
    t = _dot(raw_axis, value[1:])
    pairnorm2 = t * t + r2 * value[0] * value[0]
    if pairnorm2 == 0:
        return Complex(1), Complex(1), [Real(1), Real(0), Real(0), Real(0)]
    pairnorm = sqrt_nonnegative(pairnorm2, identity='nonzero squared pair norm')
    z2 = Complex(t, r * value[0]) / pairnorm
    z = _sqrt_circle(z2)
    if real(z) == 0:
        # Principal half-root at -1 is +i, exactly as circle_sqrt specifies.
        qa = [Real(0)] + _scale(raw_axis, 1 / r)
    else:
        qa = [real(z)] + _scale(raw_axis, value[0] / (2 * pairnorm * real(z)))
    return z, z2, qa


def _sandwich_by_quaternion(rotation_quaternion, value):
    """Unit-quaternion sandwich using the rotation's full vector directly."""
    p, q = _v(rotation_quaternion), _v(value)
    reading = _dot(p[1:], q[1:])
    return [(2 * p[0] * p[0] - 1) * q[0] - 2 * p[0] * reading] + _add(
        q[1:], _scale(p[1:], 2 * (p[0] * q[0] - reading)))


def _involution_transform(a, p, squared_circle, conjugate=True):
    """Exact R_p(z) A R_p(z)^(dagger or identity), using z squared.

    This evaluates the quadratic source identity without constructing and then
    eliminating the selected half-root. The emitted circuit still retains z.
    P^2=I is the source involution premise. For the exactly scalar input a=tI,
    use that premise directly: conjugation fixes a, and a same-side sandwich
    equals t R_p(z^2). No normalized-axis square needs to be expanded.
    """
    c, s = real(squared_circle), imag(squared_circle)
    n=a.rows
    if a.cols==n and all(a[i,j]==0 for i in range(n) for j in range(n) if i!=j):
        scalar=a[0,0]
        if all(a[j,j]==scalar for j in range(1,n)):
            return _m(a) if conjugate else scalar*(c*eye(n)+I*s*p)
    pa, ap = p * a, a * p
    pap = pa * p
    if conjugate:
        return ((1 + c) / 2) * a + ((1 - c) / 2) * pap + (I * s / 2) * (pa - ap)
    return ((1 + c) / 2) * a - ((1 - c) / 2) * pap + (I * s / 2) * (pa + ap)


def _pair_local_product(a, b, za, zb, zc, pair_first_quaternion=None,
                        first_local_quaternion=None):
    """Exact product R_ab(zc) [R_a(za) tensor R_b(zb)].

    All three generators commute. Evaluating the four Pauli coefficients
    directly avoids repeatedly multiplying dense matrices over nested fields.
    The selected circle values, including their signs, are unchanged.
    """
    ca, sa, cb, sb, cc, sc = real(za), imag(za), real(zb), imag(zb), real(zc), imag(zc)
    if pair_first_quaternion is not None:
        # q_gamma supplies sin(gamma)*a directly. Its selected quaternion
        # square-root formula avoids adjoining and then canceling ||q_v||.
        qg = _v(pair_first_quaternion)
        qa = ([ca] + _scale(a, sa) if first_local_quaternion is None
              else _v(first_local_quaternion))
        qb = _rotation(b, zb)
        b_times_qb = cb * _axis(b) + I * sb * I2
        return (kron(_qmat(_scale(qa, qg[0])), qb)
                + kron(_qmat(_qmul([Real(0)] + qg[1:], qa)), b_times_qb))
    c0 = Complex(cc * ca * cb, -sc * sa * sb)
    c1 = Complex(-sc * ca * sb, cc * sa * cb)
    c2 = Complex(-sc * sa * cb, cc * ca * sb)
    c3 = Complex(-cc * sa * sb, sc * ca * cb)
    aa, bb = _axis(a), _axis(b)
    return c0 * eye(4) + c1 * kron(aa, I2) + c2 * kron(I2, bb) + c3 * kron(aa, bb)


def _quat_root(q, return_square=False, return_quaternion=False):
    # q is a unit quaternion by the source identities. Re-normalizing it is a
    # numerical stabilization step, not an operation of the exact recovery.
    q = _v(q)
    nv2 = 1 - q[0] * q[0]
    if nv2 == 0:
        axis = [Real(0), Real(0), Real(1)]
        if q[0] == 1:
            z = Complex(1)
        elif q[0] == -1:
            z = I
        else:
            raise ExactRightRecoveryError('a scalar unit quaternion is not a sign')
        z2 = Complex(q[0])
        root_coordinates = ([Real(1), Real(0), Real(0), Real(0)] if q[0] == 1
                            else [Real(0), Real(0), Real(0), Real(1)])
    else:
        nv = sqrt_nonnegative(nv2, identity='nonzero quaternion vector norm squared')
        axis = _scale(q[1:], 1 / nv)
        z2 = Complex(q[0], nv)
        z = _sqrt_circle(z2)
        # The positive scalar part is the same selected circle half-root.
        # sin(gamma)*axis = q_vector/(2*cos(gamma)) exactly.
        half_scalar = real(z)
        root_coordinates = [half_scalar] + _scale(q[1:], 1 / (2 * half_scalar))
    result = (_qmat(root_coordinates), axis, z)
    if return_square:
        result += (z2,)
    if return_quaternion:
        result += (root_coordinates,)
    return result


def _compact_quaternion_root(q):
    """The same source root, evaluated from the canonical selected q.

    Only the final exact coordinates are canonicalized.  The original
    quaternion-root function retains every central pole and positive-root
    convention; no tower-wide sum or new branch is introduced.
    """
    _,axis,z,z2,coordinates=_quat_root(q,return_square=True,return_quaternion=True)
    axis=[canonicalize(value) for value in axis]
    coordinates=[canonicalize(value) for value in coordinates]
    z=Complex(canonicalize(real(z)),canonicalize(imag(z)))
    z2=Complex(canonicalize(real(z2)),canonicalize(imag(z2)))
    return _qmat(coordinates),axis,z,z2,coordinates


def _perpendicular(n):
    n = _v(n)
    if _norm2(n) == 0:
        raise ExactRightRecoveryError('perpendicular direction requested for zero vector')
    j = 0
    for k in range(1, 3):
        if n[k] * n[k] < n[j] * n[j]:
            j = k
    e = [Real(k == j) for k in range(3)]
    return _unit(_cross(n, e))


def _cartan(circles):
    out = eye(4)
    for z, sigma in zip(circles, PAULI):
        out = out * rotation(kron(sigma, sigma), z)
    return out


def _tri(a, b, circles):
    return tri_matrix(a, b, *circles)


def word_matrix(word):
    out = eye(8)
    for instruction in word:
        if instruction['kind'] == 'tri':
            g = _tri(*instruction['axes'], instruction['circles'])
        elif instruction['kind'] == 'local':
            g = kron(*instruction['gates'])
        else:
            raise ValueError('unknown word instruction')
        out = out * g
    return out


def _pauli_expansion_first(h):
    out = []
    for p in (I2,) + PAULI:
        out.append(Matrix([[sum((p[j, i] * h[2 * i + b, 2 * j + d]
                                 for i in range(2) for j in range(2)), Complex(0)) / 2
                            for d in range(2)] for b in range(2)]))
    return out


def _sector_second(a, axis, sign):
    p = (I2 + sign * _axis(axis)) / 2
    return Matrix([[sum((a[2 * i + b, 2 * j + d] * p[d, b]
                         for b in range(2) for d in range(2)), Complex(0))
                    for j in range(2)] for i in range(2)])


def _spinflip(a):
    yy = kron(Y, Y)
    return yy * a.T * yy


def _spin(a): return a * _spinflip(a)


def _outer_symmetric_product(D, zV, pprime, qprime, m, zu2, zv2, zd2, qconj):
    """The exact outer KAK Uc.T*Uc from equation9.12 without half roots.

    For C=D0 Ed Z0.H D.H V, spinflip(C)C equals
    V spinflip(D.H) Z0 Ed D0^2 Ed Z0.H D.H V. The physical representative
    of Uc.T*Uc is spinflip(C)C because Bm*Bm.T=-Y tensor Y.
    Every local or pair rotation below is evaluated from its defining square.
    The removed left local Z1.H leaves this symmetric product unchanged.
    """
    D = _m(D);qconj = _v(qconj)
    middle_square = qconj[0] * eye(4) + I * kron(_axis(qconj[1:]), _axis(m))
    transformed = _involution_transform(middle_square,
                         kron(_axis(pprime), _axis(qprime)), zd2, conjugate=False)
    transformed = _involution_transform(transformed, kron(_axis(pprime), I2), zu2)
    transformed = _involution_transform(transformed, kron(I2, _axis(qprime)), zv2)
    transformed = _spinflip(D.H) * transformed * D.H
    transformed = _involution_transform(transformed, kron(Z, Z), zV * zV,
                                         conjugate=False)
    return _magic_basis_transform(transformed)


def _positive_scaled_rotation(involution,z,squared_circle=None):
    """A positive multiple of the identical rotation, without its half root.

    For nonzero Re(z), sign(Re z)*[(1+Re z²)I+i Im z² P]
    equals 2*abs(Re z)*R_P(z). At the exact pole z=±i, retain the
    actual ±iP and scale1. This includes inverse principal roots correctly.
    """
    p=_m(involution);z=Complex(z)
    z2=z*z if squared_circle is None else Complex(squared_circle)
    if z2.real==-1:
        return I*z.imag*p,Real(1)
    direction=z.real.sign()
    if direction==0:raise ExactRightRecoveryError('Inconsistent unit-circle half-root pole')
    numerator=direction*((1+z2.real)*eye(p.rows)+I*z2.imag*p)
    return numerator,2*direction*z.real


def _outer_positive_left_action(D,zV,pprime,qprime,m,zu,zv,zd,zu2,zv2,zd2,qconj,qgamma):
    """Known positive multiple of C=D0 Ed Z0.H D.H V for real-column KAK.

    All selected half-root magnitudes are canceled before the action is
    multiplied by eigenvector numerators. The returned individual positive
    factors certify the scaling; their product need only be formed in debug.
    Every exact ±i pole retains its actual source sign and hence global phase.
    """
    if qconj[0]==-1:
        gamma_action=I*kron(Z,_axis(m));gamma_scale=Real(1)
    else:
        gamma_action=(1+qconj[0])*eye(4)+I*kron(_axis(qconj[1:]),_axis(m))
        gamma_scale=2*qgamma[0]
    ed,sd=_positive_scaled_rotation(kron(_axis(pprime),_axis(qprime)),zd,zd2)
    local_u,su=_positive_scaled_rotation(kron(_axis(pprime),I2),conj(zu),conj(zu2))
    local_v,sv=_positive_scaled_rotation(kron(I2,_axis(qprime)),conj(zv),conj(zv2))
    pair_v,sV=_positive_scaled_rotation(kron(Z,Z),zV,zV*zV)
    action=gamma_action*ed*local_u*local_v*_m(D).H*pair_v
    return action,(gamma_scale,sd,su,sv,sV)


def _kak_fields(raw):
    if raw.get('scalar', Complex(1)) != 1:
        raise ExactRightRecoveryError('a special-unitary KAK returned a nontrivial input scalar')
    if 'circles' not in raw:
        raise ExactRightRecoveryError('exact KAK must supply algebraic circles, not angles')
    result = {k: _m(raw[k]) for k in ('L1', 'L2', 'R1', 'R2')}
    # Exact KAK already supplies unit circles; no numerical renormalization is
    # part of the source construction.
    result['circles'] = tuple(Complex(z) for z in raw['circles'])
    result['witness'] = raw.get('witness')
    return result


def _choose_conjugator_expression(uvec, vvec, erow, verify_identities=True, known_unit_axes=False):
    """Exact §9.2 projection choice, including its exactly-zero branch."""
    uq = [Real(0)] + (_v(uvec) if known_unit_axes else _unit(uvec))
    vq = [Real(0)] + (_v(vvec) if known_unit_axes else _unit(vvec))
    erow = _v(erow)
    def project(q):
        return _scale(_add(q, _scale(_qmul(_qmul(vq, q), uq), -1)), Real(1) / 2)
    projected = project(erow)
    projected_norm_squared = _dot(erow, projected)  # P is an orthogonal projection.
    if projected_norm_squared != 0:
        norm = sqrt_nonnegative(projected_norm_squared,
               identity='e dot P e equals squared norm for orthogonal projection P')
        q = _scale(_qmul(vq, projected), 1 / norm)
        branch = 'nonzero_projected_trace_row'
    else:
        cols = [project([Real(k == j) for k in range(4)]) for j in range(4)]
        col = _first_largest([cols[j][j] for j in range(4)])
        norm = sqrt_nonnegative(cols[col][col],
               identity='diagonal entry equals squared column norm of orthogonal projection')
        q = _scale(cols[col], 1 / norm)
        branch = 'trace_row_orthogonal_projection_column'
    if verify_identities and (any(x != y for x, y in zip(_qmul(q, uq), _qmul(vq, q))) or _dot(erow, q) != 0):
        raise ExactRightRecoveryError('exact conjugator projection identity failed')
    return q, branch


def _choose_conjugator_joint(uvec,vvec,erow,verify_identities=True,known_unit_axes=False,
                             progress=None,common_norm_squared=None):
    """The identical Section9.2 projection in one exact selected field.

    Quaternion products, the zero test, and every projection-column comparison
    use native field elements. Only the prescribed final positive norm root is
    adjoined. There is no alternative conjugator or change in tie ordering.
    """
    homogeneous=common_norm_squared is not None
    u=_v(uvec) if known_unit_axes or homogeneous else _unit(uvec)
    v=_v(vvec) if known_unit_axes or homogeneous else _unit(vvec)
    erow=_v(erow)
    if len(u)!=3 or len(v)!=3 or len(erow)!=4:
        raise ValueError('Conjugator projection requires two axes and one quaternion row')
    coordinates={('u',j):value for j,value in enumerate(u)}
    coordinates.update({('v',j):value for j,value in enumerate(v)})
    coordinates.update({('e',j):value for j,value in enumerate(erow)})
    coordinates['common_axis_norm_squared']=Real(common_norm_squared) if homogeneous else Real(1)
    context=JointRealField(coordinates,progress=progress)
    zero,one=context.domain(0),context.domain(1)
    uq=[zero]+[context.values['u',j] for j in range(3)]
    vq=[zero]+[context.values['v',j] for j in range(3)]
    row=[context.values['e',j] for j in range(4)]
    N=context.values['common_axis_norm_squared']
    if context.sign(N)<=0:
        raise ExactRightRecoveryError('Homogeneous conjugator axis norm is not positive')
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)
    def multiply(a,b):
        av,bv=a[1:],b[1:]
        cross=[av[1]*bv[2]-av[2]*bv[1],av[2]*bv[0]-av[0]*bv[2],av[0]*bv[1]-av[1]*bv[0]]
        return [a[0]*b[0]-dot(av,bv)]+[a[0]*bv[j]+b[0]*av[j]-cross[j] for j in range(3)]
    def project(q):
        value=multiply(multiply(vq,q),uq)
        return [(x-y/N)/2 for x,y in zip(q,value)]
    if verify_identities and (dot(uq,uq)!=N or dot(vq,vq)!=N):
        raise ExactRightRecoveryError('Conjugator source axes do not have the declared common norm')
    projected=project(row)
    norm=dot(row,projected)
    if not norm.is_zero():
        numerator=multiply(vq,projected)
        norm=N*norm
        branch='nonzero_projected_trace_row'
    else:
        columns=[project([one if k==j else zero for k in range(4)]) for j in range(4)]
        column=0
        for j in range(1,4):
            if context.sign(columns[j][j]-columns[column][column])>0:column=j
        numerator=columns[column];norm=columns[column][column]
        branch='trace_row_orthogonal_projection_column'
    if context.sign(norm)<=0:
        raise ExactRightRecoveryError('Prescribed conjugator normalization is not positive')
    if verify_identities:
        if (multiply(numerator,uq)!=multiply(vq,numerator)
                or not dot(row,numerator).is_zero() or dot(numerator,numerator)!=norm):
            raise ExactRightRecoveryError('Exact native conjugator projection identity failed')
    context.values.update({('numerator',j):value for j,value in enumerate(numerator)})
    normalized=context.positive_roots({'conjugator_positive_norm':norm})
    denominator=normalized.values['conjugator_positive_norm']
    q=[normalized.export(normalized.values['numerator',j]/denominator) for j in range(4)]
    if progress is not None:
        progress('joint_conjugator_completed',{'branch':branch,
            'field_degree':normalized.degree,'source_column_order_preserved':True,
            'homogeneous_raw_axes':homogeneous})
    return q,branch


def _first_largest_conjugator_column(products, sign=None):
    """First maximal diagonal of K=2NP without its common N term.

    For p_i=u_i v_i, K_00=N+sum(p) and
    K_(i+1,i+1)=N-sum(p)+2p_i. Differences against column zero
    therefore have the sign of -sum_{j != i}p_j, and differences
    between vector columns have the sign of p_i-p_j. The removed
    factor is the positive rational 2, so exact ties and source order
    are unchanged. A selected native field/tower may supply ``sign``.
    """
    if len(products)!=3:
        raise ValueError('Three raw-axis coordinate products are required')
    if sign is None:sign=lambda value:value.sign()
    best=0
    for candidate in range(1,4):
        j=candidate-1
        difference=-(products[(j+1)%3]+products[(j+2)%3]) if best==0 else products[j]-products[best-1]
        if sign(difference)>0:best=candidate
    return best


def _choose_conjugator_tower(native_state, erow, verify_identities=True,
                            progress=None):
    """Evaluate the literal homogeneous projector in an existing tower.

    The source-sector constructor supplies equally scaled real raw axes and
    their established positive common squared norm. A nonzero trace row must
    already have been represented in that same selected tower; an exact zero
    row needs no conversion. All source zero/tie decisions remain native and
    exact. Only the final normalized quaternion coordinates are exported.
    """
    t=native_state['tower'];zero=t(0)
    u=[t(x) for x in native_state['raw_u']]
    v=[t(x) for x in native_state['raw_v']]
    N=t(native_state['common_norm_squared'])
    row=native_state.get('trace_row')
    if row is None:
        if not all(x==0 for x in erow):
            raise ValueError('A nonzero trace row needs an exact same-tower representation')
        row=[zero]*4
    else:
        row=[t(x) for x in row]
    if len(u)!=3 or len(v)!=3 or len(row)!=4:
        raise ValueError('Conjugator vectors have incompatible dimensions')
    source_zero_axis_fallback=N.is_zero()
    if source_zero_axis_fallback:
        u=[zero,zero,t(1)];v=[zero,zero,t(1)];N=t(1)
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),zero)
    def cross(a,b):return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
    def multiply(a,b):
        cr=cross(a[1:],b[1:])
        return [a[0]*b[0]-dot(a[1:],b[1:])]+[
            a[0]*b[j+1]+b[0]*a[j+1]-cr[j] for j in range(3)]
    if progress is not None:progress('tower_conjugator_started',{})
    if verify_identities and (N.sign()<=0 or dot(u,u)!=N or dot(v,v)!=N):
        raise ExactRightRecoveryError('Native source conjugator norm premise failed')
    products=[u[j]*v[j] for j in range(3)]
    reading=sum(products,zero)
    if all(x.is_zero() for x in row):
        transformed=[zero]*4;radial=zero;cross_uv=None
    else:
        cross_uv=cross(u,v)
        transformed=[(N+reading)*row[0]-dot(cross_uv,row[1:])]+[
            -cross_uv[j]*row[0]+(N-reading)*row[j+1]
            +u[j]*dot(v,row[1:])+v[j]*dot(u,row[1:]) for j in range(3)]
        radial=dot(row,transformed)
    if not radial.is_zero():
        numerator=multiply([zero]+v,transformed)
        norm=2*N*N*radial;branch='nonzero_projected_trace_row';column=None
    else:
        column=_first_largest_conjugator_column(products)
        if cross_uv is None:cross_uv=cross(u,v)
        diagonal=N+reading if column==0 else N-reading+2*products[column-1]
        if column==0:
            numerator=[diagonal]+[-x for x in cross_uv]
        else:
            j=column-1
            numerator=[-cross_uv[j]]+[(N-reading if i==j else zero)
                                     +u[i]*v[j]+v[i]*u[j] for i in range(3)]
        norm=2*N*diagonal;branch='trace_row_orthogonal_projection_column'
    if norm.sign()<=0:
        raise ExactRightRecoveryError('Selected native conjugator column has nonpositive norm')
    if verify_identities:
        if (dot(numerator,numerator)!=norm or dot(row,numerator)!=zero
                or multiply(numerator,[zero]+u)!=multiply([zero]+v,numerator)):
            raise ExactRightRecoveryError('Native tower conjugator identity failed')
    denominator=t.sqrt(norm,name='source_conjugator_positive_norm')
    native_q=[x/denominator for x in numerator]
    native_state['conjugator_native_quaternion']=native_q
    evidence={'method':'source_K_equals_2N_P_in_selected_quadratic_tower',
        'source_branch':branch,'first_largest_column':column,
        'source_exact_zero_axis_fallback':source_zero_axis_fallback,
        'source_column_order_preserved':True,'shared_positive_denominator_canceled':True,
        'raw_axis_norm_premise_supplied':True,'norm_premise_checked':verify_identities,
        'conjugacy_and_trace_orthogonality_checked':verify_identities,
        'selected_positive_output_norm_checked':True,
        'canonical_selected_root_output_export':True,
        'output_export_description':'exact selected QQbar value reinserted in the active field; no rounding',
        'tower':t.evidence}
    native_state['conjugator_evidence']=evidence
    q=[]
    for index,value in enumerate(native_q):
        if progress is not None:progress('tower_conjugator_export_started',{'index':index})
        # Keep the selected value, but collapse related tower radicals before
        # any later matrix product.  This is an exact canonical algebraic
        # export, not a numerical approximation or a changed source root.
        q.append(Real._from_raw(t.raw(value),checked=True))
        if progress is not None:progress('tower_conjugator_export_completed',{'index':index})
    if progress is not None:progress('tower_conjugator_completed',evidence)
    return q,branch


def _choose_conjugator_homogeneous_expression(uvec,vvec,erow,common_norm_squared,
                                             verify_identities=True,progress=None):
    """Raw-axis source projection without mandatory coordinate compaction.

    This evaluates the same fixed homogeneous identities as the native-field
    helper. Keeping a live shared-expression representation can avoid expensive
    conversion of its already related coordinates to separate minimal
    polynomials. The exact zero and first-largest-column decisions are literal.
    """
    uq,vq=[Real(0)]+_v(uvec),[Real(0)]+_v(vvec)
    row=_v(erow);N=Real(common_norm_squared)
    if progress is not None:progress('homogeneous_conjugator_inputs_received',{})
    # The main source path has already taken the exact N=0 branch. Equal-trace
    # unit quaternions prove N>0 on the remaining branch. Rechecking positivity
    # is a public/debug premise check, not a second source branch decision.
    if verify_identities and N<=0:
        raise ExactRightRecoveryError('Homogeneous conjugator axis norm is not positive')
    if verify_identities and (_dot(uq,uq)!=N or _dot(vq,vq)!=N):
        raise ExactRightRecoveryError('Conjugator raw axes have unequal declared norms')
    u,v=uq[1:],vq[1:]
    if progress is not None:progress('homogeneous_conjugator_projection_started',{})
    # K=2N P has no coordinate denominator. All its ordering and zero tests
    # agree with P because N>0. Avoid constructing any unused K column.
    products=[u[j]*v[j] for j in range(3)]
    reading=sum(products,Real(0))
    diagonals=[N+reading]+[N-reading+2*value for value in products]
    zero_row=all(value==0 for value in row)
    if zero_row:
        transformed=[Real(0)]*4;radial=Real(0);cross_uv=None
    else:
        cross_uv=_cross(u,v)
        transformed=[(N+reading)*row[0]-_dot(cross_uv,row[1:])]+_add(
            _add(_scale(cross_uv,-row[0]),_scale(row[1:],N-reading)),
            _add(_scale(u,_dot(v,row[1:])),_scale(v,_dot(u,row[1:]))))
        radial=_dot(row,transformed)
    if progress is not None:progress('homogeneous_conjugator_projection_completed',{})
    if progress is not None:progress('homogeneous_conjugator_projected_norm_test_started',{})
    if radial!=0:
        numerator=_qmul(vq,transformed)
        norm=2*N*N*radial;branch='nonzero_projected_trace_row'
    else:
        if progress is not None:progress('homogeneous_conjugator_zero_column_started',{})
        if progress is not None:progress('homogeneous_conjugator_column_pivot_started',{})
        column=_first_largest_conjugator_column(products)
        if cross_uv is None:cross_uv=_cross(u,v)
        if column==0:
            numerator=[diagonals[0]]+_scale(cross_uv,-1)
        else:
            j=column-1
            numerator=[-cross_uv[j]]+[(N-reading if i==j else Real(0))
                                     +u[i]*v[j]+v[i]*u[j] for i in range(3)]
        norm=2*N*diagonals[column]
        branch='trace_row_orthogonal_projection_column'
    if progress is not None:progress('homogeneous_conjugator_final_positive_root_started',{})
    q=_scale(numerator,1/sqrt_nonnegative(norm,
        identity='source orthogonal projection norm with common positive raw-axis factor'))
    if verify_identities and (any(a!=b for a,b in zip(_qmul(q,uq),_qmul(vq,q)))
                              or _dot(row,q)!=0):
        raise ExactRightRecoveryError('Homogeneous exact conjugator identity failed')
    if progress is not None:
        progress('homogeneous_conjugator_completed',{'branch':branch,
            'source_column_order_preserved':True,'independent_coordinate_compaction':False,
            'projector_common_positive_denominator_canceled':True})
    return q,branch


def choose_conjugator(uvec,vvec,erow,verify_identities=True,known_unit_axes=False,
                     *,common_norm_squared=None,progress=None,native_state=None):
    """Exact source projection with raw common-axis factors canceled first."""
    if native_state is not None:
        return _choose_conjugator_tower(native_state,erow,
            verify_identities=verify_identities,progress=progress)
    if common_norm_squared is not None:
        return _choose_conjugator_homogeneous_expression(uvec,vvec,erow,
            common_norm_squared,verify_identities=verify_identities,progress=progress)
    return _choose_conjugator_joint(uvec,vvec,erow,verify_identities,known_unit_axes,
        progress=progress,common_norm_squared=common_norm_squared)


def remove_fourth_root_direction(raw, verify_identities=True):
    """Eq.9.14, with the scalar and both local factors explicitly retained."""
    kd = _kak_fields(raw)
    missing = next((k for k, z in enumerate(kd['circles']) if z ** 4 == 1), None)
    if missing is None:
        raise ExactRightRecoveryError('zero spin trace has no exact fourth-root Cartan direction')
    kroot = next(k for k in range(4) if kd['circles'][missing] == I ** k)
    local = (I * PAULI[missing]) ** kroot
    scalar = (-I) ** kroot
    circles = list(kd['circles'])
    circles[missing] = Complex(1)
    left = (kd['L1'] * local, kd['L2'] * local)
    reconstructed = None
    if verify_identities:
        reconstructed = scalar * kron(*left) * _cartan(circles) * kron(kd['R1'], kd['R2'])
        original = kron(kd['L1'], kd['L2']) * _cartan(kd['circles']) * kron(kd['R1'], kd['R2'])
        if frob_squared(reconstructed - original) != 0:
            raise ExactRightRecoveryError('fourth-root removal lost a local or scalar phase')
    return {'missing': missing, 'integer': kroot, 'scalar': scalar,
            'left': left, 'circles': circles, 'reconstructed': reconstructed}


# Ascending coefficients. Only mathematical zero is ever removed or skipped.
def _padd(a, b):
    c = [Real(0)] * max(len(a), len(b))
    for i, x in enumerate(a): c[i] += x
    for i, x in enumerate(b): c[i] += x
    return c


def _pscale(a, s): return [s * x for x in a]


def _pmul(a, b):
    c = [Real(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i + j] += x * y
    return c


def _pval(a, x):
    z = Real(0)
    for c in reversed(a): z = z * x + c
    return z


def _psum(polynomials):
    out = [Real(0)]
    for p in polynomials: out = _padd(out, p)
    return out


def _polynomial_data(e, f, s, v, M, segment):
    """Original equations 8.9–8.12; no interpolated or trimmed coefficients."""
    if segment not in (0, 1): raise ValueError('path has exactly two segments')
    t = ([Real(1), Real(-1)], [Real(0), Real(1)]) if segment == 0 else ([Real(0), Real(-1)], [Real(1), Real(-1)])
    d = [_padd(_pscale(t[0], -vi[1]), _pscale(t[1], vi[0])) for vi in v]
    y = []
    for i in range(4):
        terms = []
        for j in range(4):
            if i == j: continue
            ks = [k for k in range(4) if k not in (i, j)]
            determinant = v[i][0] * v[j][1] - v[i][1] * v[j][0]
            terms.append(_pscale(_pmul(d[ks[0]], d[ks[1]]), -s[i] * s[j] ** 2 * determinant))
        y.append(_psum(terms))
    zraw = []
    for component in range(2):
        terms = []
        for j in range(4):
            product = [Real(1)]
            for k in range(4):
                if k != j: product = _pmul(product, d[k])
            terms.append(_pscale(product, s[j] ** 2 * v[j][component]))
        zraw.append(_psum(terms))
    z = [_pscale(zraw[1], -1), zraw[0]]
    r2 = _psum([_pmul(yi, yi) for yi in y])
    qs = []
    for i in range(4):
        vit = _padd(_pscale(t[0], v[i][0]), _pscale(t[1], v[i][1]))
        jviz = _padd(_pscale(z[0], -v[i][1]), _pscale(z[1], v[i][0]))
        qs.append(_padd(_pscale(_pmul(r2, vit), s[i]), _pscale(_pmul(y[i], jviz), -1)))
    P = [_psum([_pscale(y[i], e[i][j + 1]) for i in range(4)]) for j in range(3)]
    Q = [_psum([_pscale(qs[i], f[i][j]) for i in range(4)]) for j in range(4)]
    # The regularized v17 parameters make the deleted factor ||M P||^2/4
    # strictly positive. Use r_0 = sum s_i scalar(f_i) product_{k != i} d_k.
    # No divisions by d_k. Keep the original P,Q for the exact recovery.
    terms = []
    for i in range(4):
        term = [s[i]*f[i][0]]
        for k in range(4):
            if k != i:
                term = _pmul(term,d[k])
        terms.append(term)
    F = _psum(terms)
    return {'P': P, 'Q': Q, 'F': F, 't': t, 'y': y, 'z': z,
            'q_coefficients': qs, 'd': d}


def select_axis_root(polynomials):
    """Prescribed §8.4 choice, retaining even and arbitrarily close roots.

    Input is the two reduced ascending coefficient arrays for the path.
    Exact endpoint tests precede the first sign-changing segment; the smallest
    interior real root is chosen, including an even-multiplicity root.
    """
    if len(polynomials) != 2: raise ValueError('two path polynomials are required')
    coefficients = [[Real(c) for c in p] for p in polynomials]
    endpoint_values = []
    for segment, u in ((0, Real(0)), (0, Real(1)), (1, Real(1))):
        value = _pval(coefficients[segment], u)
        endpoint_values.append({'segment': segment, 'u': u, 'value': value})
        if value == 0:
            return segment, u, {'kind': 'exact_endpoint_zero', 'segment': segment,
                 'u': u, 'endpoint_tests': endpoint_values,
                 'polynomial_coefficients_ascending': coefficients[segment],
                 'exact_algebraic_isolation_claimed': True}
    for segment in (0, 1):
        F = coefficients[segment]
        if _pval(F, Real(0)) * _pval(F, Real(1)) < 0:
            roots = [(root, multiplicity) for root, multiplicity in real_roots(F)
                     if root > 0 and root < 1]
            if not roots:
                raise ExactRightRecoveryError('exact sign-changing polynomial has no interior real root')
            # Foundation returns roots sorted; make the selection explicit.
            u, multiplicity = roots[0]
            for root, mult in roots[1:]:
                if root < u: u, multiplicity = root, mult
            if not is_polynomial_root(F, u):
                raise ExactRightRecoveryError('selected algebraic root does not satisfy original coefficients')
            return segment, u, {'kind': 'exact_smallest_root', 'segment': segment,
                 'u': u, 'multiplicity': multiplicity, 'root_candidates': len(roots),
                 'endpoint_tests': endpoint_values,
                 'polynomial_coefficients_ascending': F,
                 'selected_embedding_root_membership': root_membership_witness(F, u),
                 'exact_algebraic_isolation_claimed': True}
    raise ExactRightRecoveryError('source endpoint/oddness sign selection failed')


def _axis_polynomial_root(e, f, s, v, M, return_raw=False):
    data = [_polynomial_data(e, f, s, v, M, k) for k in (0, 1)]
    segment, u, witness = select_axis_root([d['F'] for d in data])
    selected = data[segment]
    rebinder = RootFieldRebinder(selected['F'], u,allow_general=False)
    if rebinder.evidence['theta_relation_available']:
        P_coefficients, Q_coefficients = rebinder.apply((selected['P'], selected['Q']))
    else:
        P_coefficients, Q_coefficients = selected['P'], selected['Q']
    P = [_pval(p, u) for p in P_coefficients]
    Q = [_pval(p, u) for p in Q_coefficients]
    P2, Q2 = _norm2(P), _norm2(Q)
    if P2 == 0 or Q2 == 0:
        raise ExactRightRecoveryError('regularized polynomial returned an exactly zero normalization')
    witness.update({'degree_at_most': 3, 'P_norm_squared': P2,
                    'Q_norm_squared': Q2,
                    'selected_root_field_rebinding': dict(rebinder.evidence),
                    'both_path_polynomials': [d['F'] for d in data]})
    Pnorm = sqrt_nonnegative(P2, identity='nonzero polynomial axis squared norm')
    Qnorm = sqrt_nonnegative(Q2, identity='nonzero polynomial quaternion squared norm')
    result = (_scale(P, 1 / Pnorm), _scale(Q, 1 / Qnorm), witness)
    if return_raw:
        result += ({'P':P,'Q':Q,'P_norm':Pnorm,'Q_norm':Qnorm,
                    'Q_vector_norm_squared':_norm2(Q[1:]),'rebinder':rebinder},)
    return result


def regularize_cartan(circles, p):
    """Select the first of exactly sixteen Eq.8.3 candidates using Eq.8.4."""
    eta = Real(Fraction(1, 1 << p))
    alpha, lam = eta / 16, eta / 2048
    sigma0 = Real(Fraction(1, 1 << (p + 12)))
    trials = []
    for j in range(16):
        t = lam * (1 + Real(j) / 16)
        zeta = (1 + I * t) ** 2 / (1 + t * t)
        candidate = [circles[k] * zeta ** (2 ** k) for k in range(3)]
        protected = [imag(z * z) for z in candidate]
        for a, b in ((candidate[0], candidate[1]), (candidate[0], candidate[2]), (candidate[1], candidate[2])):
            plus, minus = a * b, a * conj(b)
            protected.extend((imag(plus), imag(minus), real(plus), real(minus)))
        accepted = all(abs(x) >= lam / 128 for x in protected)
        trials.append({'candidate_index': j, 'protected_values': protected, 'accepted': accepted})
        if accepted:
            return candidate, {'candidate_index': j, 'lambda': lam, 'alpha': alpha,
                'sigma0': sigma0, 'protected_minimum': min(abs(x) for x in protected),
                'trials': trials, 'candidate_menu_size': 16}
    raise ExactRightRecoveryError('none of the sixteen prescribed Cartan regularizations passed')


def prepare_right(Q2, Q3, zV, epsilon='1e-8', p=None, kak=None, initial_kak=None,
                  verify_identities=True, progress=None,initial_relative=None,
                  initial_kak_factorization=None):
    """Recover the staged right data using exact decisions.

    ``verify_identities=False`` omits redundant dense source-identity checks
    when the caller already supplies exact SU(4) factors and independently
    certifies the final rational circuit. It does not omit any branch or root
    selection. Omitted checks are marked unevaluated and are never reported as
    successful exact verifications.
    ``initial_relative`` may supply the identical source Q2.H*Q3 through a
    correlated evaluation. The dense identity is checked in debug mode;
    otherwise that exact relation is an explicit caller premise. It changes
    neither Q2/Q3 nor the source regularization and signed KAK choices.
    ``initial_kak_factorization`` may retain a positive multiple of that same
    initial relative matrix, its individual positive scale factors and their
    squared product. This evaluates the identical magic symmetric product
    before canceling the shared normalization; dense checks remain optional.
    """
    eps_fraction = epsilon if isinstance(epsilon, Fraction) else Fraction(str(epsilon))
    if not 0 < eps_fraction < 1: raise ValueError('require 0 < epsilon < 1')
    minimum_p = max(0, eps_fraction.denominator.bit_length() - eps_fraction.numerator.bit_length())
    if (eps_fraction.numerator << minimum_p) < eps_fraction.denominator: minimum_p += 1
    p = minimum_p if p is None else int(p)
    if p < minimum_p: raise ValueError('p does not meet the requested binary accuracy')
    factorization_used=(kak is None and initial_kak is None and initial_kak_factorization is not None)
    def source_initial_kak(h):
        options={}
        if factorization_used:
            factor=initial_kak_factorization
            action=_m(factor['positive_action'])
            scales=tuple(Real(x) for x in factor['positive_scale_factors'])
            scale_squared=Real(factor['positive_scale_square'])
            if action.shape!=(4,4):raise ValueError('Initial positive action must have order four')
            if verify_identities:
                scale=Real(1)
                for value in scales:
                    if certified_real_sign(value)<=0:
                        raise ValueError('An initial KAK scale factor is not strictly positive')
                    scale*=value
                if scale*scale!=scale_squared:
                    raise ValueError('Initial KAK scale square does not equal the factor product squared')
                if frob_squared(action-scale*h)!=0:
                    raise ValueError('Initial positive action differs from the declared relative matrix')
            _notify(progress,'initial_positive_action_symmetric_product_started')
            transformed=_magic_basis_transform(action)
            symmetric=transformed.T*transformed/scale_squared
            _notify(progress,'initial_positive_action_symmetric_product_completed')
            options={'compact_input':False,'magic_symmetric_product':symmetric,
                     'left_action':action,'left_action_scale_factors':scales}
            if 'unphased_positive_action' in factor or 'unit_phase' in factor:
                if 'unphased_positive_action' not in factor or 'unit_phase' not in factor:
                    raise ValueError('Initial unphased action metadata requires its exact unit phase')
                options.update(left_action_unphased=_m(factor['unphased_positive_action']),
                    left_action_unit_phase=Complex(factor['unit_phase']),
                    left_action_scale_square=scale_squared)
        return signed_kak(h,verify_identities=verify_identities,known_special_unitary=True,
            progress=lambda event,data:_notify(progress,'initial_kak_'+event,**data),**options)
    selected_kak = kak if kak is not None else source_initial_kak
    return _prepare_right(Q2, Q3, zV, eps_fraction, p, selected_kak, initial_kak,
                          bool(verify_identities), progress, kak is None,
                          initial_relative=initial_relative,
                          initial_positive_factorization_used=factorization_used)


def _prepare_right(Q2, Q3, zV, epsilon, p, kak, initial_kak, verify_identities, progress,
                   default_kak=False,initial_relative=None,
                   initial_positive_factorization_used=False):
    A, D = _m(Q2), _m(Q3)
    if (A.rows, A.cols) != (4, 4) or (D.rows, D.cols) != (4, 4):
        raise ValueError('right blocks must be 4 by 4')
    if verify_identities:
        for name, value in (('Q2', A), ('Q3', D)):
            if frob_squared(value.H * value - eye(4)) != 0 or value.det() != 1:
                raise ValueError(name + ' must be exactly special unitary')
    zaxis = [Real(0), Real(0), Real(1)]
    if isinstance(zV, Matrix):
        V = _m(zV)
        zV = Complex(V[0, 0])
        if frob_squared(V - _pair_rotation(zaxis, zaxis, zV)) != 0:
            raise ValueError('V is not the declared exact ZZ circle')
    else:
        # LEFT supplies a selected exact unit circle. Direction normalization
        # would add a redundant root and is not a source recovery operation.
        zV = Complex(zV)
        V = _pair_rotation(zaxis, zaxis, zV)
    if verify_identities and zV * conj(zV) != 1:
        raise ValueError('zV must be an exact unit circle')
    Hin=A.H*D if initial_relative is None else _m(initial_relative)
    if Hin.shape!=(4,4):raise ValueError('Initial relative matrix must have order four')
    if initial_relative is not None and verify_identities and frob_squared(Hin-A.H*D)!=0:
        raise ValueError('Supplied initial relative matrix differs from Q2.H*Q3')
    _notify(progress, 'initial_kak_started')
    kd = _kak_fields(initial_kak if initial_kak is not None else kak(Hin))
    L1, L2, R1, R2 = [kd[k] for k in ('L1', 'L2', 'R1', 'R2')]
    initial_reconstruction = None
    if verify_identities:
        initial_reconstruction = kron(L1, L2) * _cartan(kd['circles']) * kron(R1, R2)
        if frob_squared(initial_reconstruction - Hin) != 0:
            raise ExactRightRecoveryError('initial signed KAK does not reconstruct the exact relative matrix')
    circles, regularization = regularize_cartan(kd['circles'], p)
    alpha, sigma0 = regularization['alpha'], regularization['sigma0']
    g = _quat(R1 * L1)
    gp = [(2 * sigma0 if x >= 0 else -2 * sigma0) if abs(x) < 2 * sigma0 else x for x in g]
    gp = _unit(gp)
    L1 = R1.H * _qmat(gp)
    Hreg = kron(L1, L2) * _cartan(circles) * kron(R1, R2)
    _notify(progress, 'regularization_completed', candidate_index=regularization['candidate_index'])
    regularization_error_squared = None
    if verify_identities:
        regularization_error_squared = frob_squared(Hreg - Hin)
        if regularization_error_squared >= alpha * alpha / 4:
            raise ExactRightRecoveryError('exact regularization exceeds the manuscript alpha/2 budget')
    E = [I2] + [I * sigma for sigma in PAULI]
    e = [_quat(L1 * x * R1) for x in E]
    f = [_quat(L2 * x * R2) for x in E]
    s = [x[0] for x in e]
    ca, cb, cc = [real(z) for z in circles]
    sa, sb, sc = [imag(z) for z in circles]
    coefficients = [Complex(ca * cb * cc, sa * sb * sc),
                    Complex(-ca * sb * sc, -sa * cb * cc),
                    Complex(-sa * cb * sc, -ca * sb * cc),
                    Complex(-sa * sb * cc, -ca * cb * sc)]
    v = [(real(x), imag(x)) for x in coefficients]
    h = _pauli_expansion_first(Hreg)
    Mcols = [_scale(_bloch(h[0].H * h[j + 1] + h[j + 1].H * h[0]), 2) for j in range(3)]
    M = Matrix([[Mcols[j][i] for j in range(3)] for i in range(3)])
    # Fixed exact representation compaction before multiplying coefficient
    # polynomials. This changes no original coefficient or selected embedding.
    _notify(progress, 'axis_input_compaction_started')
    e = [[canonicalize(x) for x in row] for row in e]
    f = [[canonicalize(x) for x in row] for row in f]
    s = [row[0] for row in e]
    v = [tuple(canonicalize(x) for x in row) for row in v]
    M = compact_matrix(M)
    _notify(progress, 'axis_input_compaction_completed')
    _notify(progress, 'axis_polynomial_started')
    pprime, rQ, root_witness, raw_axis_data = _axis_polynomial_root(e, f, s, v, M,
                                                                return_raw=True)
    rebinder = raw_axis_data.pop('rebinder')
    if rebinder.evidence['theta_relation_available']:
        e, f, s, v, M, h, Hreg = rebinder.apply((e, f, s, v, M, h, Hreg))
    root_witness['selected_root_field_rebinding'] = dict(rebinder.evidence)
    _notify(progress, 'axis_polynomial_completed', root_kind=root_witness['kind'],
            segment=root_witness['segment'])
    _notify(progress, 'gram_axes_started')
    correction = sum((pprime[k] * h[k + 1] for k in range(3)), zeros(2))
    Bplus, Bminus = h[0] + correction, h[0] - correction
    raw_gram_axes = [_bloch(B.H * B) for B in (Bplus, Bminus)]
    gram_norm_squared = _norm2(raw_gram_axes[0])
    if gram_norm_squared == 0:
        raise ExactRightRecoveryError('protected Gram axis has zero norm')
    if verify_identities and _norm2(raw_gram_axes[1]) != gram_norm_squared:
        raise ExactRightRecoveryError('unitary diagonal blocks have unequal Gram spectra')
    gram_norm = sqrt_nonnegative(gram_norm_squared,
             identity='equal singular spectra of equal-size diagonal unitary blocks give common Gram-vector norm')
    gram_axes = [_scale(g, 1 / gram_norm) for g in raw_gram_axes]
    _notify(progress, 'gram_axes_completed')
    nv2 = raw_axis_data['Q_vector_norm_squared']
    if nv2 != 0:
        nv = sqrt_nonnegative(nv2, identity='nonzero raw polynomial quaternion vector norm squared')
        qprime = _scale(raw_axis_data['Q'][1:], 1 / nv)
        zv2 = Complex(raw_axis_data['Q'][0], -nv) / raw_axis_data['Q_norm']
        zv = _sqrt_circle(zv2)
        sector_rotation_branch = 'noncentral_quaternion'
    else:
        difference = _add(raw_gram_axes[0], _scale(raw_gram_axes[1], -1))
        qprime = _perpendicular(difference) if _norm2(difference) != 0 else zaxis
        zv = zv2 = Complex(1)
        sector_rotation_branch = 'central_quaternion_identity_adjoint'
    _notify(progress, 'sector_rotation_selected', branch=sector_rotation_branch)
    Rv = _rotation(qprime, zv) if verify_identities else None
    if nv2 != 0:
        zdfour, projected_norm_squared,alignment_invariants = _homogeneous_projected_gram_circle(
            *raw_gram_axes, raw_axis_data['Q'][1:],
            gram_norm_squared=gram_norm_squared, axis_norm_squared=nv2,
            verify_identities=verify_identities,common_projection_from_root=True,
            return_invariants=True)
    else:
        zdfour, projected_norm_squared = _projected_gram_circle(*gram_axes, qprime,
                                                              verify_identities=verify_identities)
    _notify(progress, 'sector_alignment_invariants_completed')
    if projected_norm_squared != 0:
        zd2 = _sqrt_circle(zdfour)
        zd = _sqrt_circle(zd2)
    else:
        zd = zd2 = Complex(1)
    _notify(progress, 'sector_alignment_circle_selected')
    # The two rotations are about the same axis and compose at the doubled
    # circle. No expanded intermediate rotated/projected vector is required.
    if nv2!=0:
        m,midpoint_evidence=joint_midpoint_axis(*raw_gram_axes,raw_axis_data['Q'],
            progress=lambda event,data:_notify(progress,'sector_midpoint_'+event,**data),
            with_evidence=True)
    else:
        m = _rotate_axis(qprime, None, gram_axes[0], squared_circle=zd2)
        midpoint_evidence={'method':'central_quaternion_source_axis_rotation',
                           'exact_value_changed':False}
    T = kron(I2, Rv) if verify_identities else None
    Ed = _pair_rotation(pprime, qprime, zd) if verify_identities else None
    # Eq8.7 gives T H T by four real quaternion sandwiches. Conjugation by Ed
    # then depends only on zd squared. This avoids transient half-root fields.
    pair_pauli = kron(_axis(pprime), _axis(qprime))
    native_sector_state=None
    sector_evidence={'method':'central_quaternion_literal_source_sectors'}
    plus_coordinates=minus_coordinates=None
    if nv2!=0:
        native_outputs,sector_evidence=joint_source_sector_rotations(
            e,f,v,raw_axis_data['P'],raw_axis_data['Q'],raw_gram_axes,
            progress=lambda event,data:_notify(progress,'source_sector_'+event,**data),
            with_evidence=True,export_outputs=False,auxiliary={'D':D,'zV':zV})
        native_sector_state=native_outputs['native_state']
    if native_sector_state is None or verify_identities:
        transformed_f = [_inverse_root_sandwich(rQ, fi) for fi in f]
        plus_coordinates, minus_coordinates = _aligned_sector_coordinates(e, transformed_f,
                        [Complex(*vi) for vi in v], pprime, qprime, m, zd2)
    aligned = None
    if verify_identities:
        transformed_h = sum((Complex(*v[i]) * kron(_qmat(e[i]),_qmat(transformed_f[i]))
                            for i in range(4)), zeros(4))
        aligned = _involution_transform(transformed_h, pair_pauli, zd2)
    _notify(progress, 'sector_alignment_completed')
    _notify(progress, 'equal_trace_rotation_started')
    def export_sector_circle(key):
        tower=native_sector_state['tower'];value=native_sector_state[key]
        return Complex(tower.export(value[0]),tower.export(value[1]))
    def export_sector_quaternion(key):
        tower=native_sector_state['tower']
        return [tower.export(x) for x in native_sector_state[key]]
    if native_sector_state is not None:
        # Retain the doubled control circle for the literal debug trace and
        # later outer construction. The primary trace row and linked sector
        # decisions remain native; no composed coordinate is reimported.
        zu2=export_sector_circle('zu_squared')
        w=zu=v0=v1=None
        if verify_identities:
            w=export_sector_circle('w');zu=export_sector_circle('zu')
            v0=export_sector_quaternion('v0');v1=export_sector_quaternion('v1')
    else:
        determinant_plus = sum((x * x for x in plus_coordinates), Complex(0))
        w = _sqrt_circle(determinant_plus)
        qplus_values, qminus_values = ([x * conj(w) for x in plus_coordinates],
                                        [x * w for x in minus_coordinates])
        if verify_identities and any(imag(x) != 0 for x in qplus_values + qminus_values):
            raise ExactRightRecoveryError('linked sector determinants did not yield real quaternion coordinates')
        qp = [real_from_identity(x,identity='linked determinant root gives exact SU(2) sector') for x in qplus_values]
        qm = [real_from_identity(x,identity='linked determinant root gives exact SU(2) sector') for x in qminus_values]
        zu2 = _pair_circle(_dot(pprime, [qp[k] - qm[k] for k in range(1, 4)]), qp[0] - qm[0])
        zu = _sqrt_circle(zu2)
        v0 = _sandwich_quaternion(pprime, zu, qp, squared_circle=zu2)
        v1 = _sandwich_quaternion(pprime, zu, qm, squared_circle=zu2)
    Z0 = kron(_rotation(pprime, zu), Rv) if verify_identities else None
    # Ed commutes with R_p'(zu) tensor I. Equation9.4 therefore gives these
    # same sector quaternions directly, without expanding and re-reading S.
    V0, V1 = (_qmat(v0), _qmat(v1)) if verify_identities else (None, None)
    S = Ed * Z0 * Hreg * Z0 * Ed.H if verify_identities else None
    _notify(progress, 'conjugator_started')
    common_vector_norm_squared = (native_sector_state['physical_common_norm_squared']
        if native_sector_state is not None else 1 - v0[0] * v0[0])
    if common_vector_norm_squared == 0:
        uvec = vvec = zaxis
        conjugator_axis_norm_squared=Real(1)
    elif native_sector_state is not None:
        # These selected tower vectors differ from the physical ones only by
        # one established positive scalar, which cancels from source P.
        uvec=vvec=None;conjugator_axis_norm_squared=None
    else:
        # The source normalized axes have the same positive denominator.
        # P(q)=(q-raw_v*q*raw_u/N)/2 and the nonzero-branch norm is
        # sqrt(N*||P(e)||^2). Cancel that common factor before importing
        # the raw vectors into the shared field; all source branches agree.
        uvec,vvec=v0[1:],v1[1:]
        conjugator_axis_norm_squared=common_vector_norm_squared
    def trace_row(t):
        return [imag(trace(t))] + [real(trace(kron(sigma, _axis(m)) * t)) for sigma in PAULI]
    def local_adjoint(k):
        k = _involution_transform(k, kron(_axis(pprime), I2), conj(zu2))
        return _involution_transform(k, kron(I2, _axis(qprime)), conj(zv2))
    native_trace_row_available=(native_sector_state is not None
                               and 'trace_row' in native_sector_state)
    erow=None
    if not native_trace_row_available or verify_identities:
        cr, si = real(zV * zV), imag(zV * zV)
        erow = [Real(0)] * 4
        if cr != 0:
            k0 = _spin(D.H)
            T0 = _involution_transform(local_adjoint(k0), pair_pauli, zd2, conjugate=False)
            erow = _add(erow, _scale(trace_row(T0), cr))
        if si != 0:
            k1 = D.H * kron(Z, Z) * _spinflip(D.H)
            T1 = I * _involution_transform(local_adjoint(k1), pair_pauli, zd2, conjugate=False)
            erow = _add(erow, _scale(trace_row(T1), si))
    if verify_identities:
        C0 = Ed * Z0.H * D.H
        direct_erow = _add(_scale(trace_row(C0 * _spinflip(C0)), cr),
                          _scale(trace_row(I * C0 * kron(Z, Z) * _spinflip(C0)), si))
        if any(a != b for a, b in zip(erow, direct_erow)):
            raise ExactRightRecoveryError('doubled-circle spin trace differs from equation9.6')
        if native_trace_row_available:
            tower=native_sector_state['tower']
            represented_row=[tower.export(x) for x in native_sector_state['trace_row']]
            if any(a!=b for a,b in zip(erow,represented_row)):
                raise ExactRightRecoveryError('Native trace contraction differs from the literal source trace row')
    use_native_conjugator=(native_sector_state is not None
        and ('trace_row' in native_sector_state or all(x==0 for x in erow)))
    if native_sector_state is not None and not use_native_conjugator and uvec is None:
        tower=native_sector_state['tower']
        uvec=[tower.export(x) for x in native_sector_state['raw_u']]
        vvec=[tower.export(x) for x in native_sector_state['raw_v']]
        conjugator_axis_norm_squared=tower.export(native_sector_state['common_norm_squared'])
    qconj, conjugator_branch = choose_conjugator(uvec, vvec, erow, verify_identities,
        known_unit_axes=True,common_norm_squared=conjugator_axis_norm_squared,
        native_state=native_sector_state if use_native_conjugator else None,
        progress=lambda event,data:_notify(progress,'conjugator_'+event,**data))
    if use_native_conjugator:
        if not verify_identities:
            zu=export_sector_circle('zu')
        tail,quaternion_tail_evidence=source_quaternion_tail(native_sector_state,
            with_evidence=True,export_outputs=False,verify_identities=verify_identities,
            progress=lambda event,data:_notify(progress,'native_tail_'+event,**data))
        _notify(progress,'compact_source_quaternion_root_started')
        qroot,n,zgamma,zgamma2,qgamma=_compact_quaternion_root(qconj)
        _notify(progress,'compact_source_quaternion_root_completed')
        alpha_pole=(quaternion_tail_evidence['source_trace_cancel_branch']==
                    'negative_real_pair_positive_imaginary_half_root')
        keys=['zalpha','zalpha2','zbeta','h0']
        if not alpha_pole:keys.append('qalpha')
        if verify_identities:keys.extend(['qt','h_quaternion'])
        exported=export_quaternion_tail(tail,keys=keys,
            progress=lambda event,data:_notify(progress,'native_tail_'+event,**data))
        zalpha,zalpha2,zbeta,h0=[exported[key] for key in (
            'zalpha','zalpha2','zbeta','h0')]
        qalpha=[Real(0)]+list(n) if alpha_pole else exported['qalpha']
        qt=exported.get('qt');h_quaternion=exported.get('h_quaternion')
        if not verify_identities:qroot=None
        quaternion_tail_evidence=dict(quaternion_tail_evidence,
            external_quaternion_root_evaluation='literal_source_root_on_canonical_qconj_then_exact_coordinate_canonicalization',
            external_root_source_poles_and_positive_root_preserved=True,
            negative_alpha_pole_compact_source_axis_reused=alpha_pole)
    else:
        if native_sector_state is not None and not verify_identities:
            _notify(progress,'linked_sector_output_export_started')
            w=export_sector_circle('w');zu=export_sector_circle('zu')
            v0=export_sector_quaternion('v0')
            _notify(progress,'linked_sector_output_export_completed')
        qroot, n, zgamma, zgamma2, qgamma = _quat_root(qconj, return_square=True,
                                                   return_quaternion=True)
        qt = _conjugate_by_square_root(qconj, v0)
        zalpha, zalpha2, qalpha = _trace_cancel_rotation(qconj[1:],
                               1 - qconj[0] * qconj[0], n, qt)
        zbeta = _sqrt_circle(conj(w))
        h_quaternion = _sandwich_by_quaternion(qalpha, qt)
        h0 = h_quaternion[1:]
        quaternion_tail_evidence={'method':'literal_source_quaternion_tail',
                                  'dense_identity_checks_evaluated':bool(verify_identities)}
    D0 = _pair_rotation(n, m, zgamma) if verify_identities else None
    Vt = _qmat(qt) if verify_identities else None
    DS = D0 * S * D0.H if verify_identities else None
    Z1 = kron(_rotation(n, zalpha), _rotation(m, zbeta)) if verify_identities else None
    # In9.9 the spectator circle is canceled by z_beta squared=w conjugate.
    # The remaining quaternion is the explicitly stated single-qubit sandwich.
    hmatrix = Z1 * DS * Z1 if verify_identities else None
    Q2reg = D * Hreg.H
    _notify(progress, 'outer_matrix_started')
    # Pminus dagger = Z1 dagger * (D0 Ed Z0 dagger D dagger V).
    # The known left local tensor cancels exactly from Uc.T Uc, so §14.4's
    # entire Cayley/eigenkernel/linked-root calculation uses the smaller core.
    # Reattachment reproduces its prescribed signed local lift.
    if native_sector_state is not None:
        native_action,positive_action_evidence=source_positive_action(native_sector_state,
            with_evidence=True,verify_identities=verify_identities,
            progress=lambda event,data:_notify(progress,'native_positive_action_'+event,**data))
        _,outer_core_evidence=prepare_outer_core_from_positive_action(native_sector_state,
            native_action,with_evidence=True,verify_identities=verify_identities,
            progress=lambda event,data:_notify(progress,'native_outer_core_'+event,**data))
        outer_core=export_outer_core(native_sector_state,
            progress=lambda event,data:_notify(progress,'native_outer_core_'+event,**data))
        # Preserve the very same selected positive divisor already used by
        # all sixteen source-core entries. Later spectral columns may reuse
        # it together with their original kernel normalization, avoiding a
        # new mixed square root for each column without changing any value.
        native_action['original_positive_scale']=native_sector_state[
            'outer_core_native_packet']['positive_divisor']
        native_action['original_positive_scale_identity']=(
            'The source outer-core constructor verifies all five strictly positive action scales and their defining square product. Its existing positive_divisor is their product kappa, so kappa>0 and kappa^2=scale_square.')
        inner_minus_evidence={
            'method':'same_source_inner_factors_retained_in_positive_action',
            'separate_inner_matrix_materialized':False,
            'source_pair_and_two_local_factors_preserved':True,
            'source_positive_action_factorization':positive_action_evidence}
    else:
        native_action=None
        gamma_pair = qgamma[0] * eye(4) + kron(_qmat([Real(0)] + qgamma[1:]), _axis(m))
        inner_minus = _pair_local_product(pprime, qprime, conj(zu), conj(zv), zd)
        inner_minus_evidence={'method':'literal_commuting_pair_local_Pauli_expansion',
                              'source_central_quaternion_branch_retained':True}
        outer_core = gamma_pair * inner_minus * D.H * V
        outer_core_evidence={'method':'literal_source_outer_core_product',
                             'source_central_quaternion_branch_retained':True}
    outer_left1 = _qmat([qalpha[0]] + _scale(qalpha[1:], -1))
    outer_left2 = _rotation(m, conj(zbeta))
    _notify(progress, 'outer_symmetric_product_started')
    if native_sector_state is not None:
        outer_symmetric_product,outer_symmetric_evidence=source_outer_symmetric_product(
            native_sector_state,with_evidence=True,export_outputs=True,
            verify_identities=verify_identities,
            progress=lambda event,data:_notify(progress,'native_outer_s_'+event,**data))
    else:
        outer_symmetric_product = _outer_symmetric_product(D,zV,pprime,qprime,m,
                                                           zu2,zv2,zd2,qconj)
        outer_symmetric_evidence={'method':'literal_doubled_involution_outer_spin_product',
                                  'source_central_quaternion_branch_retained':True}
    _notify(progress, 'outer_symmetric_product_completed')
    if native_action is None:
        outer_left_action,outer_positive_scales=_outer_positive_left_action(D,zV,pprime,qprime,m,
            zu,zv,zd,zu2,zv2,zd2,qconj,qgamma)
        left_action_options={'left_action':outer_left_action,
                             'left_action_scale_factors':outer_positive_scales}
        positive_action_evidence={'method':'literal_positive_source_factor_product',
                                  'positive_scale_factor_count':len(outer_positive_scales)}
    else:
        left_action_options={'left_action_native':native_action}
    _notify(progress, 'outer_kak_started')
    outer_kak = _kak_fields(signed_kak_left_factored(outer_left1, outer_left2,
        outer_core, verify_identities=verify_identities, kak=None if default_kak else kak,
        magic_symmetric_product=outer_symmetric_product,
        **left_action_options,
        known_real_spin_trace=True,
        progress=lambda event,data:_notify(progress,'outer_kak_'+event,**data)))
    _notify(progress, 'outer_kak_completed')
    Pplus = Pminus = None
    if verify_identities:
        Pminus = outer_core.H * kron(outer_left1.H, outer_left2.H)
        Qprimeplus = D0 * Z1 * Ed * Z0
        Pplus = V.H * Q2reg * Qprimeplus.H
    removed = remove_fourth_root_direction(outer_kak, verify_identities)
    missing, kroot, removed_scalar = removed['missing'], removed['integer'], removed['scalar']
    reduced_circles, reduced_left = removed['circles'], removed['left']
    removed_reconstruction = removed['reconstructed']
    if verify_identities and frob_squared(removed_reconstruction - Pminus.H) != 0:
        raise ExactRightRecoveryError('fourth-root removal lost a local or scalar phase')
    r = _adjoint_axis(reduced_left[0], [Real(j == missing) for j in range(3)])
    zt2 = _pair_circle(_dot(h0, _cross(n, r)), _dot(h0, r))
    zt = _sqrt_circle(zt2)
    ct, st = real(zt2), imag(zt2)
    hc = _dot(n, h0) * st
    vs = _add(h0, _scale(n, (ct - 1) * _dot(n, h0)))
    Wt = outer_core.H * kron(outer_left1.H * _rotation(n, conj(zt)), outer_left2.H)
    vsnorm = _norm(vs)
    if vsnorm != 0:
        input_axis = _scale(vs, 1 / vsnorm)
        observable_branch = 'nonzero_relative_vector'
    else:
        input_axis = _rotate_axis(n, zt, _perpendicular(r), squared_circle=zt2)
        observable_branch = 'scalar_relative_blocks'
    O = Wt * kron(_axis(input_axis), I2) * Wt.H
    localv = [real_from_identity(trace(kron(sigma, I2) * O) / 4,
              identity='Hermitian observable has real Pauli coefficients') for sigma in PAULI]
    correlation = Matrix([[real_from_identity(trace(kron(a, b) * O) / 4,
                           identity='Hermitian observable has real Pauli coefficients')
                           for b in PAULI] for a in PAULI])
    column = _first_largest([sum((real(correlation[j, k]) ** 2 for j in range(3)), Real(0)) for k in range(3)])
    cv = [real(correlation[j, column]) for j in range(3)]
    if _norm2(cv) != 0:
        d = _unit(cv)
        corrw = [sum((d[j] * real(correlation[j, k]) for j in range(3)), Real(0)) for k in range(3)]
        mR = _unit(corrw)
    else:
        # At exactly zero correlation its factorization axis is free.  Retain
        # the source's v perpendicular d convention even on this zero branch.
        d = _perpendicular(localv) if _norm2(localv) != 0 else zaxis
        corrw, mR = [Real(0)] * 3, zaxis
    identities = {} if not verify_identities else {
        'initial_signed_kak': frob_squared(initial_reconstruction - Hin) == 0,
        'doubled_circle_sector_alignment': frob_squared(aligned - Ed * T * Hreg * T * Ed.H) == 0,
        'termwise_sector_readout': frob_squared(_qmat(plus_coordinates) - _sector_second(aligned,m,1)) == 0
                  and frob_squared(_qmat(minus_coordinates) - _sector_second(aligned,m,-1)) == 0,
        'sector_commutator': frob_squared(aligned * kron(I2, _axis(m)) - kron(I2, _axis(m)) * aligned) == 0,
        'sector_quaternion_sandwich': frob_squared(V0 - _sector_second(S, m, 1) * conj(w)) == 0
              and frob_squared(V1 - _sector_second(S, m, -1) * w) == 0,
        'equal_sector_trace': trace(V0) == trace(V1),
        'conjugacy': frob_squared(V1 - _qmat(qconj) * V0 * _qmat(qconj).H) == 0,
        'trace_row_dot_conjugator': _dot(erow, qconj) == 0,
        'transported_sector_quaternion': frob_squared(Vt - _sector_second(DS, m, 1) * conj(w)) == 0,
        'pure_relative_inner': frob_squared(hmatrix - I * kron(_axis(h0), I2)) == 0,
        'relative_outer_blocks': frob_squared(Pplus.H * Pminus - I * kron(_axis(h0), I2)) == 0,
        'outer_imag_spin_trace': imag(trace(_spin(Pminus.H))) == 0,
        'missing_cartan_fourth_root': outer_kak['circles'][missing] == I ** kroot,
        'fourth_root_removal': frob_squared(removed_reconstruction - Pminus.H) == 0,
        'rank_one_correlation': frob_squared(correlation - Matrix([[d[j] * corrw[k] for k in range(3)] for j in range(3)])) == 0,
        'orthogonal_observable_vectors': _dot(localv, d) == 0,
        'polynomial_physical_equation': _dot(rQ[1:], _v(M * Matrix(pprime))) == 0,
    }
    failed = [name for name, value in identities.items() if not value]
    if failed: raise ExactRightRecoveryError('exact right preparation identities failed: ' + ', '.join(failed))
    _notify(progress, 'prepared', conjugator_branch=conjugator_branch,
            observable_branch=observable_branch)
    return {'stage': 'right_prepared_waiting_for_nL', 'Q2': Q2reg, 'Q3': D,
        'original_Q2': A, 'H_regularized': Hreg, 'V': V, 'zV': zV,
        'm_R': mR, 'p': p, 'epsilon': epsilon, 'root_witness': root_witness,
        'exact_identities': identities,
        'diagnostics': {'right_regularization_frobenius_squared': regularization_error_squared,
                        'initial_relative_premise_supplied':initial_relative is not None,
                        'initial_relative_identity_checked':bool(initial_relative is not None and verify_identities),
                        'initial_positive_factorization_used':bool(initial_positive_factorization_used),
                        'initial_positive_factorization_dense_identity_checked':bool(
                            initial_positive_factorization_used and verify_identities),
                        'sector_evaluation':sector_evidence,
                        'quaternion_tail_evaluation':quaternion_tail_evidence,
                        'inner_minus_evaluation':inner_minus_evidence,
                        'outer_core_evaluation':outer_core_evidence,
                        'positive_left_action_evaluation':positive_action_evidence,
                        'outer_symmetric_product_evaluation':outer_symmetric_evidence,
                        'conjugator_evaluation':native_sector_state['conjugator_evidence'] if use_native_conjugator else {
                            'method':'source_homogeneous_projector_numerator_K_equals_2N_P',
                            'source_identity_used':'K^2=2N K for equal-length raw unit-quaternion directions',
                            'positive_common_axis_norm_premise_supplied':True,
                            'axis_norm_and_positivity_checks_evaluated':bool(verify_identities),
                            'conjugacy_and_trace_orthogonality_checks_evaluated':bool(verify_identities),
                            'dense_projector_square_identity_evaluated':False,
                            'first_largest_column_order_preserved':True},
                        'regularization_budget_squared': alpha * alpha / 4,
                        'regularization_strict_bound_verified': verify_identities,
                        'regularization_analytic_frobenius_upper': Real(Fraction(249, 512)) * alpha,
                        'regularization_bound_source': 'Manuscript equation 8.6'},
        'regularization': regularization,
        'dense_identity_checks_evaluated': verify_identities,
        'arithmetic_status': 'exact algebraic arithmetic in selected embedding',
        'internal': {'pprime': pprime, 'qprime': qprime, 'zu': zu, 'zv': zv, 'zd': zd,
          'n': n, 'm': m, 'zalpha': zalpha, 'zbeta': zbeta, 'zgamma': zgamma,
          'defining_squared_circles': {'zu': zu2, 'zv': zv2, 'zd': zd2,
                                      'zgamma': zgamma2, 'zalpha': zalpha2, 'zt': zt2},
          'zt': zt, 'hc': hc, 'vs': vs, 'vsnorm': vsnorm, 'Wt': Wt,
          'input_axis': input_axis, 'observable': O, 'localv': localv, 'd': d,
          'corrw': corrw, 'Pplus': Pplus, 'Pminus': Pminus,
          'outer_factorization': {'core': outer_core, 'left1': outer_left1,
                                  'left2': outer_left2,
                                  'kak_witness': outer_kak.get('witness')},
          'sector_rotation_branch': sector_rotation_branch,
          'midpoint_evaluation':midpoint_evidence,
          'conjugator_branch': conjugator_branch, 'observable_branch': observable_branch,
          'removed_cartan_direction': missing, 'removed_cartan_integer': kroot,
          'removed_scalar_phase': removed_scalar,
          'removed_local_factors': reduced_left, 'reduced_cartan_circles': reduced_circles}}


def finish_right(state, n_L, kak=None, verify_identities=None, progress=None):
    if verify_identities is None:
        verify_identities = state.get('dense_identity_checks_evaluated', True)
    _notify(progress, 'axis_completion_started')
    a = state['internal']
    nL = _unit(n_L)
    zaxis = [Real(0), Real(0), Real(1)]
    d, v, w, mR = a['d'], a['localv'], a['corrw'], state['m_R']
    if _norm2(w) != 0:
        plane_normal = _cross(zaxis, nL)
        intersection = _cross(plane_normal, d)
        nR = _perpendicular(d) if _norm2(plane_normal) == 0 or _norm2(intersection) == 0 else _unit(intersection)
        ell = _dot(d, _cross(nR, v))
        zE = _sqrt_circle(_pair_circle(-ell, _norm(w)))
        ER = _pair_rotation(nR, mR, zE)
    else:
        nR, zE, ER = nL, Complex(1), eye(4)
    transformed = ER.H * a['observable'] * ER
    an = [real_from_identity(trace(kron(sigma, I2) * transformed) / 4,
          identity='Hermitian observable has real Pauli coefficients') for sigma in PAULI]
    zs = _sqrt_circle(Complex(a['hc'], -a['vsnorm']))
    Ba, Bv = _axis_to_su2(an), _axis_to_su2(a['input_axis'])
    F = kron(Ba.H, I2) * kron(_rotation(an, zs), I2) * ER.H * a['Wt'] * kron(Bv, I2)
    _notify(progress, 'outer_block_split_started')
    Fp, Fm = F[:2, :2], F[2:4, 2:4]
    zeta = _sqrt_circle(Fp.det())
    vp, vm = Fp * conj(zeta), Fm * zeta
    J, bn, zz = _quat_root(_quat(vp * vm.H))
    L = J.H * vp
    k1, k2 = _rotation(an, zeta) * Ba * Bv.H, L
    word = [
        {'kind': 'tri', 'axes': (an, bn), 'circles': (zs, Complex(1), zz),
         'source': '9.24 outer; control-to-third edge exactly zero'},
        {'kind': 'local', 'gates': (I2, k1, k2), 'source': '9.23 outer local tensor'},
        {'kind': 'tri', 'axes': (a['n'], a['m']),
         'circles': (a['zalpha'] * conj(a['zt']), a['zbeta'], a['zgamma']),
         'source': '9.24 middle'},
        {'kind': 'tri', 'axes': (a['pprime'], a['qprime']),
         'circles': (a['zu'], a['zv'], a['zd']), 'source': '9.24 inner'}]
    matrix, target = None, None
    identities = dict(state['exact_identities'])
    if verify_identities:
        matrix = word_matrix(word)
        target = block_diag(ER.H * state['V'].H * state['Q2'], ER.H * state['V'].H * state['Q3'])
        identities.update({
        'center_n_axis_coplanarity': _dot(nR, _cross(zaxis, nL)) == 0,
        'outer_observable_localization': frob_squared(transformed - kron(_axis(an), I2)) == 0,
        'outer_block_diagonality': frob_squared(F[:2, 2:4]) + frob_squared(F[2:4, :2]) == 0,
        'linked_outer_determinants': Fm.det() == conj(zeta) ** 2,
        'outer_quaternion_split': frob_squared(vm - J.H * L) == 0,
            'right_three_triangle_matrix': frob_squared(matrix - target) == 0})
    failed = [name for name, value in identities.items() if not value]
    if failed: raise ExactRightRecoveryError('exact right finalization identities failed: ' + ', '.join(failed))
    _notify(progress, 'recovered', triangle_count=3,
            dense_identity_checks_evaluated=bool(verify_identities))
    return {'stage': 'right_recovered', 'E_R': ER, 'zE': zE, 'n_R': nR, 'm_R': mR,
        'Q2': state['Q2'], 'Q3': state['Q3'], 'word_matrix_order': word,
        'word_chronological': list(reversed(word)), 'matrix': matrix,
        'target_matrix': target, 'exact_identities': identities,
        'dense_identity_checks_evaluated': bool(verify_identities),
        'diagnostics': state['diagnostics'], 'root_witness': state['root_witness'],
        'zero_pair': {'triangle_chronological': 3, 'pair': (1, 3), 'circle': Complex(1)},
        'arithmetic_status': state['arithmetic_status'],
        'source_sections': 'Manuscript §§8–9, equations 8.2–9.24'}
