"""Exact scalar evaluation of the manuscript14.4 safe-pole norm test.

For S in SU(4), det(I+zS)=z²d is real after removing z², for |z|=1.
The identity ||adj(I+zS)||_F²=d'²-d d'' evaluates the same adjugate
comparison without multiplying16 cofactor absolute squares. Derivatives are
with respect to the argument of z. No approximate spectrum is used.
"""
from .exact_scalar import Real, Complex, real_from_identity
from .exact_matrix import as_matrix, eye


def special_unitary_four_invariants(matrix, *, verify_identities=False):
    """Return tr(S), e2(S) under the explicit exact SU(4) premise.

    The caller supplies a matrix constructed in SU(4), or requests the
    independent dense input checks here. Symmetry is not needed for this norm
    identity; the manuscript's Cayley matrix additionally is symmetric.
    """
    matrix=as_matrix(matrix)
    if matrix.shape!=(4,4):raise ValueError('A4by4 matrix is required')
    if verify_identities and (matrix.H*matrix!=eye(4) or matrix.det()!=1):
        raise ValueError('The safe-pole scalar identity requires exact SU(4)')
    trace=sum((matrix[j,j] for j in range(4)),Complex(0))
    e2=sum((matrix[i,i]*matrix[j,j]-matrix[i,j]*matrix[j,i]
            for i in range(4) for j in range(i+1,4)),Complex(0))
    if verify_identities and e2.imag!=0:
        raise ArithmeticError('The SU(4) second elementary invariant is not real')
    e2=real_from_identity(e2,identity='unitary determinant-one4by4 characteristic polynomial is self-inversive')
    return {'trace':trace,'e2':e2,
            'method':'exact_SU4_trace_and_six_principal_second_minors',
            'special_unitarity_status':('expanded_equality_checked' if verify_identities
                                         else 'caller_source_construction_premise')}


def cayley_inverse_norm_numerator(invariants, pole, *, verify_circle=False):
    """Return the exact determinant scale and squared adjugate Frobenius norm.

    If exp(i theta_j) are the four unit eigenvalues, d(phi) is a signed
    product of2cos((theta_j+phi)/2). Thus -(log|d|)'' is
    sum_j1/|1+z exp(i theta_j)|² wherever d!=0. Multiplying by d²
    proves the polynomial adjugate identity; continuity covers singular poles.
    The function makes no singularity or acceptance decision itself.
    """
    z=Complex(pole)
    if verify_circle and z.real*z.real+z.imag*z.imag!=1:
        raise ValueError('A unit-circle pole is required')
    trace=Complex(invariants['trace']);e2=Real(invariants['e2'])
    z2=z*z
    rotated=z.conjugate()*trace
    d=2*z2.real+2*rotated.real+e2
    first=-4*z2.imag+2*rotated.imag
    second=-8*z2.real-2*rotated.real
    numerator=first*first-d*second
    return {'determinant_real':d,'adjugate_frobenius_squared':numerator,
            'determinant_squared':d*d,
            'method':'exact_dprime_squared_minus_d_dsecond_identity',
            'source_comparison':'adjugate_squared <=25 determinant_squared',
            'identity_status':'proved_by_SU4_characteristic_and_unit_circle_identity'}


def special_unitary_cayley_adjugate(matrix, pole, invariants=None):
    """Evaluate the literal adjugate of I+zS using the SU(4) identity.

    Cayley--Hamilton and S inverse = S adjoint give
    S cubed = a S squared - b S + conjugate(a) I - S adjoint.
    Substitution in the degree-three adjugate polynomial cancels its cubic
    terms. The identity includes singular poles; it never divides by a
    determinant or changes the source's selected pole.
    """
    matrix=as_matrix(matrix)
    if matrix.shape!=(4,4):raise ValueError('A4by4 matrix is required')
    if invariants is None:invariants=special_unitary_four_invariants(matrix)
    z=Complex(pole);a=Complex(invariants['trace']);b=Real(invariants['e2'])
    z2=z*z
    return ((1+a*z+b*z2)*eye(4)-z*(1+a*z)*matrix
            +z2*(matrix*matrix)+(z2*z)*matrix.H)


def special_unitary_cayley_polynomial(invariants,pole,determinant_real=None):
    """Ascending monic coefficients of det(t I - Ac), Ac from (14.14).

    This evaluates the same polynomial through the scalar characteristic
    invariants of S. The Cayley eigenvalue relation is
    lambda=conjugate(z)*(1+16it)/(1-16it). Pairing conjugate terms in the
    determinant substitution gives the real coefficients below. The caller
    has selected a nonsingular source pole; all divisions remain exact.
    """
    z=Complex(pole);z2=z*z
    rotated=Complex(invariants['trace'])*z.conjugate()
    b=Real(invariants['e2'])
    c,s,r,im=z2.real,z2.imag,rotated.real,rotated.imag
    d=(2*c+2*r+b) if determinant_real is None else Real(determinant_real)
    return [(2*c-2*r+b)/(16**4*d),
            (8*s+4*im)/(16**3*d),
            (-12*c+2*b)/(16**2*d),
            (-8*s+4*im)/(16*d),Real(1)]
