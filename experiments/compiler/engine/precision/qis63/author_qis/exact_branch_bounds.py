"""Outward bounds for late recovery. Large DAG values never require a floor here."""
from .exact_scalar import Real, is_deferred_raw

def bounds(x,bits):
    if isinstance(x,Real) and is_deferred_raw(x._v):
        return x._v.rational_enclosure(bits)
    return x.interval(bits)

def structural_zero(x):
    if is_deferred_raw(x._v):
        return x._v.op=='rational' and x._v.data==0
    return x==0

def preserves_parity(A):
    """Sufficient condition for [A, ZZ]=0. An unproved zero skips the shortcut."""
    return all(structural_zero(v) for i in range(4) for j in range(4)
               if (i.bit_count()^j.bit_count())&1 for v in (A[i,j].real,A[i,j].imag))
