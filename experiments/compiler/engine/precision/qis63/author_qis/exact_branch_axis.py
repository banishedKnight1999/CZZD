"""Exact right-axis identities for equations 9.14–9.19 and 14.12–14.17.

The inputs are the original Cayley eigenbasis columns *after* both orientation
choices.  The source kernel may supply any positive multiple of each column.
The signed coordinate list uses one-based indices and zero-based Python axes.
"""
from __future__ import annotations
from fractions import Fraction

# J_i = B_m^dagger (i sigma_i tensor I) B_m, ordered X, Y, Z.
_ROWS = ((-3,-4,1,2), (-4,3,-2,1), (-2,1,4,-3))
_IMAGE_OF_FIRST = (2,3,1)


def _axis(k):
    if type(k) is not int or k not in range(3):
        raise ValueError("The missing direction must be X=0, Y=1, or Z=2")
    return k


def action(i, x):
    if len(x)!=4:
        raise ValueError("A four-coordinate real spectral column is required")
    return tuple(x[a-1] if a>0 else -x[-a-1] for a in _ROWS[_axis(i)])


def _dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))


def homogeneous_axis(columns, missing):
    """Return a positive multiple of Ad(R1^dagger) e_missing with no roots.

    columns[j] is aligned with column j of O in (14.17). O is in SO(4).
    The right local tensor is B_m O^T B_m^dagger.  Applying
    O J_missing O^T = sum_i d_i J_i to O e0 gives O e_p. Since
    (J_x u, J_y u, J_z u) is orthogonal with lengths ||u||, each
    coordinate numerator is <J_i u, v>, for u = nu0 O e0, v = nup O ep.
    This remains valid on whole repeated eigenspaces and includes both
    quaternion sign lifts. No division or choice of a new basis occurs.
    """
    if len(columns)!=4:raise ValueError("Four ordered columns are required")
    p=_IMAGE_OF_FIRST[_axis(missing)]
    u,v=tuple(columns[0]),tuple(columns[p])
    if len(u)!=4 or len(v)!=4:raise ValueError("Wrong column length")
    return tuple(_dot(action(i,u),v) for i in range(3))


def _sign(x):
    if callable(getattr(x,'sign',None)):return x.sign()
    if x>0:return 1
    if x<0:return -1
    if x==0:return 0
    raise ArithmeticError("Undecided exact comparison")


def orient_observable_axis(columns, missing, selected_column, *,
        sqrt_nonnegative, sign=_sign, exact_zero=None, zero=0,
        source_basis_premise, nonzero_column_premise, audit=False):
    """Evaluate precisely the axis of the original nonzero selected column.

    The original first-longest-column comparison has already been made.
    Never call for the zero-correlation branch. The square-root callback has
    the same keyword interface as author_qis.exact_scalar.sqrt_nonnegative.
    The optional zero predicate must be exact on the unnormalized pair field.
    """
    for s in (source_basis_premise,nonzero_column_premise):
        if not isinstance(s,str) or not s.strip():raise ValueError("Missing constructor premise")
    p=_IMAGE_OF_FIRST[_axis(missing)]
    u,v=columns[0],columns[p]
    c=tuple(selected_column)
    if len(c)!=3:raise ValueError("Three real correlation coordinates are required")
    g=list(homogeneous_axis(columns,missing))
    h=_dot(g,c)
    orientation=sign(h)
    if orientation not in (-1,1):
        raise ArithmeticError("Nonzero rank-one source column required")
    normsq=_dot(u,u)*_dot(v,v)
    if audit:
        if sign(_dot(u,v))!=0 or sign(normsq)<=0 or sign(_dot(g,g)-normsq)!=0:
            raise ArithmeticError("The retained pair does not satisfy its kernel premises")
        if any(sign(g[i]*c[j]-g[j]*c[i])!=0 for i in range(3) for j in range(i)):
            raise ArithmeticError("Selected column is outside the recovered line")
    zeros=[]
    if exact_zero is not None:
        for i,x in enumerate(g):
            if exact_zero(x):
                zeros.append(i)
                g[i]=zero
    norm=sqrt_nonnegative(normsq,identity='Positive product of two squared source kernel norms')
    axis=tuple(zero if i in zeros else orientation*x/norm for i,x in enumerate(g))
    return axis,dict(missing=missing,source_columns=[0,p],
        numerator_formula='dot(J_i * raw[0], raw[p])',orientation=int(orientation),
        kernel_premise=source_basis_premise,selected_column_premise=nonzero_column_premise,
        selected_column_index_changed=False,checked_zeros=zeros,
        pair_and_collinearity_checked=bool(audit),whole_basis_revalidated=False)


def basis_chart(axis, *, real_interval, sqrt_nonnegative, complex_pair,
                make_matrix, known_unit, check_sign=None):
    """Return B Z B^dagger = axis.sigma, applied only in Tri lowering.

    Overlapping charts make the choice independent of exact z=0 decisions.
    The returned circle axes, signs and unrounded Tri are preserved. A changed
    basis can change the individual entries after the final encoding.
    """
    x,y,z=axis
    if not isinstance(known_unit,str) or not known_unit.strip():
        raise ValueError("Name the established unit-axis premise")
    if check_sign is not None and check_sign(x*x+y*y+z*z-1)!=0:
        raise ValueError("Unit axis required")
    bits=8
    while True:
        lo,hi=map(Fraction,real_interval(z,bits))
        if not -1<=hi or not lo<=1 or lo>hi:raise ValueError("Invalid unit-axis enclosure")
        if hi-lo<=Fraction(1,8):break
        bits*=2
    if lo>=Fraction(-1,2):
        a=sqrt_nonnegative((1+z)*Fraction(1,2),identity='North chart radicand at least 1/4')
        b=complex_pair(x,y)/(2*a)
        ac=a
        bc=complex_pair(x,-y)/(2*a)
        chart='north'
    else:
        if hi>=Fraction(1,2):raise ArithmeticError("South chart proof failed")
        b=sqrt_nonnegative((1-z)*Fraction(1,2),identity='South chart radicand at least 1/4')
        a=complex_pair(x,-y)/(2*b)
        ac=complex_pair(x,y)/(2*b)
        bc=b
        chart='south'
    return make_matrix([[a,-bc],[b,ac]]),dict(
        chart=chart,unit_premise=known_unit,z_bounds=[str(lo),str(hi)],
        radicand_lower_bound='1/4',division_denominator_lower_bound='1',
        unit_checked=check_sign is not None)


def exact_basis(v, known_unit=True, *, with_witness=False):
    """Adapter for the exact IR's spectator basis conversion only."""
    from .exact_scalar import Real,Complex,sqrt_nonnegative
    from .exact_matrix import Matrix
    from .exact_algebra import unit
    from .exact_branch_bounds import bounds
    coordinates=tuple(Real(t) for t in (v if known_unit else unit(v)))
    value,proof=basis_chart(coordinates,real_interval=bounds,
        sqrt_nonnegative=sqrt_nonnegative, complex_pair=Complex,make_matrix=Matrix,
        known_unit="Source Tri uses a normalized spectator axis")
    return (value,proof) if with_witness else value
