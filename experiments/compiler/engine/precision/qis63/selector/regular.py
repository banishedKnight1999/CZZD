"""A short rational SU(8) perturbation. Four tests are still mandatory."""
from selector.perturb import (_anchor, _adjoint, _G, _integer_form, _multiply, _reduce,
                            _rational_form, _unitary, four_certificate, perturb)


def involution(P, p):
    """R = A diag(λ,λ,λ,λ,λ*,λ*,λ*,λ*) A†. Return P R exactly."""
    if type(p) is not int or p < 1:
        raise ValueError("expected p >= 1")
    U, d = _integer_form(P)
    _unitary(U, d, special=True)
    A, a = _anchor()
    m = 1 << (p+8)
    AD = [[z * _G(m*m-1, 2*m if j<4 else -2*m) for j,z in enumerate(r)] for r in A]
    W, b = _reduce(_multiply(U, _multiply(AD, _adjoint(A))), d*a*a*(m*m+1))
    _unitary(W, b, special=True)
    return _rational_form(W, b)


def regularize(P, p):
    cert = four_certificate(P)
    if cert['passed']:
        return P, dict(path='origin', step=0, four=cert)
    V = involution(P, p)
    extra = four_certificate(V)
    if extra['passed']:
        return V, dict(path='involution', step=1, step_bits=p+8, four=extra,
                      origin_failure=cert['failed'])
    V, record = perturb(P, p, try_origin=False)
    record.update(path='cayley', origin_failure=cert['failed'], short_failure=extra['failed'])
    return V, record
