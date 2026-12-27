"""The same ordered real-root primitive for small radical factorizations.

Explicit selected positive radicals avoid forming an unnecessary norm
polynomial. All signs are exact. Multiplicities come from the original
polynomial, including the doubled multiplicity of a zero squared root.
Unsupported polynomials return None to the general finite field solver.
"""
from .exact_scalar import Real,sqrt_nonnegative
from .exact_interval import certified_real_sign


def _quadratic(coefficients):
    values=[Real(x) for x in coefficients]
    while values and certified_real_sign(values[-1])==0:values.pop()
    if not values:raise ValueError('The zero polynomial has no finite root enumeration')
    if len(values)==1:return []
    if len(values)==2:return [(-values[0]/values[1],1)]
    c,b,a=values
    discriminant=b*b-4*a*c
    direction=certified_real_sign(discriminant)
    if direction<0:return []
    center=-b/(2*a)
    if direction==0:return [(center,2)]
    radical=sqrt_nonnegative(discriminant,identity='exact discriminant sign is positive')
    absolute_a=a if certified_real_sign(a)>0 else -a
    radius=radical/(2*absolute_a)
    return [(center-radius,1),(center+radius,1)]


def small_real_roots(coefficients):
    """Return sorted exact roots/multiplicities, or None when not applicable."""
    values=[Real(x) for x in coefficients]
    while values and certified_real_sign(values[-1])==0:values.pop()
    if not values:raise ValueError('The zero polynomial has no finite root enumeration')
    if len(values)<=3:return _quadratic(values)
    if len(values)!=5:return None
    even=(certified_real_sign(values[1])==0 and certified_real_sign(values[3])==0)
    if not even:
        # Recognize a scalar multiple of an exact squared quadratic. Both
        # coefficient identities are required; a repeated-root guess from
        # approximate eigenvalues is never used. This includes two whole
        # double eigenspaces and one quadruple root.
        monic=[value/values[4] for value in values]
        p=monic[3]/2;q=(monic[2]-p*p)/2
        if (certified_real_sign(monic[1]-2*p*q)!=0
                or certified_real_sign(monic[0]-q*q)!=0):return None
        return [(root,2*multiplicity) for root,multiplicity in _quadratic([q,p,1])]
    squared_roots=_quadratic([values[0],values[2],values[4]])
    negative=[];zero=[];positive=[]
    for square,multiplicity in squared_roots:
        direction=certified_real_sign(square)
        if direction<0:continue
        if direction==0:
            zero.append((Real(0),2*multiplicity))
            continue
        root=sqrt_nonnegative(square,identity='selected squared root is exactly positive')
        negative.append((-root,multiplicity));positive.append((root,multiplicity))
    # The quadratic roots are strictly ascending. The positive square root
    # preserves their order; negation reverses it without a new comparison.
    return list(reversed(negative))+zero+positive
