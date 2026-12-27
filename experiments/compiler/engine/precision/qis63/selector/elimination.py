"""Exact binary resultant and its antipodal quotient, manuscript (4.6)–(4.10).
The padded chart in forms uses (1+y^2)e. _prepare divides it out in the
input coefficient rows before taking the norm. This removes exactly the
spurious factor (1+y^2)^216 of the degree-1728 padded determinant.
"""
from hashlib import sha256
from time import perf_counter

from selector.projection import _Poly, _prepare, _rank_minor
from selector.forms import build


def digest(coeffs):
    # Signed hexadecimal, constant order first. Avoid decimal digit limits.
    h=sha256()
    for c in coeffs:
        h.update((hex(c)+'\n').encode('ascii'))
    return h.hexdigest()


def quotient(pi):
    """Primitive integer Psi with pi(y) proportional to y^648 Psi(y-1/y)."""
    if len(pi)!=1297 or not pi[0] or pi[0]!=pi[-1]:
        raise ArithmeticError('projection fails Delta_P or expected degree 1296')
    if any(pi[i]!=(-1)**i*pi[1296-i] for i in range(648)):
        raise ArithmeticError('antipodal coefficient identity failed')
    # Clenshaw expansion in C_k = y^k+(-1/y)^k, C_0=2, C_1=z.
    z=_Poly([0,1])
    b1,b2=_Poly(),_Poly()
    for c in pi[:648:-1]:
        b1,b2=_Poly([c])+z*b1+b2,b1
    psi=(_Poly([pi[648]])+z*b1+b2+b2).primitive().coeffs()
    if len(psi)!=649 or abs(psi[-1])!=abs(pi[0]):
        raise ArithmeticError('degree or content lost in quotient')
    if psi[-1]<0:
        psi=[-x for x in psi]
    return psi


def eliminate(f,progress=None):
    start=perf_counter()
    forms=build(f)
    stats=dict(build_s=perf_counter()-start,max_form_bits=max(abs(n).bit_length()
        for rows in forms.values() for r in rows for n in r))
    if progress: progress('forms_built',dict(stats))
    start=perf_counter()
    rows,unweighted,chart=_prepare([forms['B'],forms['Z']])
    if not unweighted or rows is None:
        raise ArithmeticError('invalid input gauge or identically zero cubic')
    rank,res=_rank_minor(*rows)
    if rank!=3:
        raise ArithmeticError('identically zero resultant despite Delta_P')
    # Input swap sign raised to 216 is +1. Primitive content is immaterial.
    pi=res.primitive().coeffs()
    stats.update(projection_s=perf_counter()-start,projection_degree=len(pi)-1,
        chart=chart,projection_sha256=digest(pi))
    if progress: progress('projection_built',dict(stats))
    start=perf_counter()
    psi=quotient(pi)
    stats.update(quotient_degree=len(psi)-1,quotient_bits=max(c.bit_length() for c in psi),
        quotient_sha256=digest(psi),quotient_s=perf_counter()-start)
    if progress: progress('quotient_built',dict(stats))
    return forms,psi,stats

