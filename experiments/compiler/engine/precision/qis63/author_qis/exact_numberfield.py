"""Selected real roots over one exact coefficient field (manuscript §12).

FLINT 3.6.0's generic QQbar polynomial solver forms all independent coefficient
conjugate combinations.  This module retains their common field instead.  A
single exact field norm supplies rational-polynomial root candidates; Sturm
counts in the original selected real embedding retain precisely its roots and
its squarefree multiplicities.  No approximate root or rounded coefficient is
substituted for an algebraic input.
"""
from __future__ import annotations

from fractions import Fraction
from math import isqrt
import ctypes

from . import exact_scalar as s
from .integer_io import integer_text, integer_value, fraction_text, fraction_value

b=s._backend
QPOLY=b.PolynomialRing(b.QQ)
QBARPOLY=b.PolynomialRing(b.QQbar)
NESTED=b.PolynomialRing(QPOLY)

# Public signatures in FLINT v3.6.0 nf_elem.h and qqbar.h. The context accessor
# agrees with NF_CTX in src/gr/nf.c; runtime element-size checks precede use.
b.libflint.nf_elem_get_fmpq_poly.argtypes=(
    ctypes.POINTER(b.fmpq_poly_struct),ctypes.POINTER(b.nf_elem_struct),ctypes.c_void_p)
b.libflint.nf_elem_get_fmpq_poly.restype=None
b.libflint.qqbar_equal_fmpq_poly_val.argtypes=(
    ctypes.POINTER(b.qqbar_struct),ctypes.POINTER(b.fmpq_poly_struct),
    ctypes.POINTER(b.qqbar_struct))
b.libflint.qqbar_equal_fmpq_poly_val.restype=ctypes.c_int
b.libflint.qqbar_evaluate_fmpq_poly.argtypes=(
    ctypes.POINTER(b.qqbar_struct),ctypes.POINTER(b.fmpq_poly_struct),
    ctypes.POINTER(b.qqbar_struct))
b.libflint.qqbar_evaluate_fmpq_poly.restype=None

_ROOT_RECORDS={}
_ROOT_MODELS={}


def _q(value):
    value=Fraction(value)
    return (s._domain_integer(b.QQ,value.numerator)
            /s._domain_integer(b.QQ,value.denominator))


def _fraction(value):
    return Fraction(integer_value(str(value.numerator())),
                    integer_value(str(value.denominator())))


def _minpoly(value):
    expression=value.fexpr(formula=False,root_index=True)
    polynomial,index=expression.args()
    return tuple(integer_value(str(v)) for v in polynomial.args()),integer_value(str(index))


def _signature(values):
    # Mathematical identity caches compare the complete canonical selected
    # minimal-polynomial records. A cryptographic digest would introduce an
    # unnecessary collision assumption into an otherwise exact root predicate.
    return tuple(_minpoly(value) for value in values)


def _rational_representation(value):
    return [_fraction(b.QQ(value))]


def _verified_representation(value,theta,representation):
    polynomial=b.QQx_fmpq_poly(QPOLY([_q(c) for c in representation]))
    return bool(b.libflint.qqbar_equal_fmpq_poly_val(
        value._ref,polynomial._ref,theta._ref))


def _quadratic_data(value):
    polynomial,_=_minpoly(value)
    if len(polynomial)!=3:return None
    c,bb,a=polynomial
    center=Fraction(-bb,2*a)
    variance=Fraction(bb*bb-4*a*c,4*a*a)
    if variance<=0:
        raise ArithmeticError("A selected irrational real quadratic has nonpositive discriminant")
    direction=1 if value>b.QQbar(_q(center)) else -1
    return center,variance,direction


def quadratic_coefficient_field(values):
    """Exact same-quadratic-field recognition; returns None if not applicable."""
    irrational=[(i,v) for i,v in enumerate(values)
                if not b.libflint.qqbar_is_rational(v._ref)]
    if not irrational:return None
    if any(len(_minpoly(v)[0])!=3 for _,v in irrational):return None
    # Minimize the defining-polynomial height deterministically.
    index,theta=min(irrational,key=lambda item:(
        max(abs(c).bit_length() for c in _minpoly(item[1])[0]),item[0]))
    center,variance,direction=_quadratic_data(theta)
    representations=[]
    for value in values:
        if b.libflint.qqbar_is_rational(value._ref):
            representations.append(_rational_representation(value));continue
        other_center,other_variance,other_direction=_quadratic_data(value)
        ratio=other_variance/variance
        numerator,denominator=isqrt(ratio.numerator),isqrt(ratio.denominator)
        if numerator*numerator!=ratio.numerator or denominator*denominator!=ratio.denominator:
            return None
        slope=Fraction(numerator,denominator)*direction*other_direction
        representation=[other_center-slope*center,slope]
        if not _verified_representation(value,theta,representation):
            raise ArithmeticError("Exact quadratic-field embedding verification failed")
        representations.append(representation)
    return theta,representations,dict(method="exact_quadratic_discriminant_ratios",
                                     generator_coefficient_index=index,
                                     all_embeddings_verified_exactly=True)


def _raw_interval(value,bits):
    scale=1<<bits
    lower=integer_value(str(b.ZZ((value*s._domain_integer(b.QQbar,scale)).floor())))
    return Fraction(lower,scale),Fraction(lower+1,scale)


def _round_interval(lo,hi,bits):
    scale=1<<bits
    scaled_lo=lo*scale;scaled_hi=hi*scale
    return (Fraction(scaled_lo.numerator//scaled_lo.denominator,scale),
            Fraction(-((-scaled_hi.numerator)//scaled_hi.denominator),scale))


def _poly_interval(coefficients,interval,bits):
    lo=hi=Fraction(0)
    a,bb=interval
    for coefficient in reversed(coefficients):
        products=(lo*a,lo*bb,hi*a,hi*bb)
        lo,hi=_round_interval(min(products)+coefficient,max(products)+coefficient,bits)
    return lo,hi


class SelectedNumberField:
    """One canonical native number field with its separately selected real root."""
    def __init__(self,theta):
        self.theta=theta
        self.minimal_polynomial,self.root_index=_minpoly(theta)
        self.degree=len(self.minimal_polynomial)-1
        self.K=b.NumberField_nf([s._domain_integer(b.ZZ,c) for c in self.minimal_polynomial])
        if b.libgr.gr_ctx_sizeof_elem(self.K._ref)!=ctypes.sizeof(b.nf_elem_struct):
            raise ImportError("FLINT number-field element ABI differs from its pinned binding")
        self.pointer=b.libgr.gr_ctx_data_as_ptr(self.K._ref)
        self.generator=self.K.gen()
        self.P=b.PolynomialRing(self.K)
        self._intervals={}
        self._signs={}

    def element(self,representation):
        value=self.K(0)
        for coefficient in reversed(representation):
            value=value*self.generator+self.K(_q(coefficient))
        return value

    def coefficients(self,value):
        result=b.QQx_fmpq_poly()
        b.libflint.nf_elem_get_fmpq_poly(result._ref,value._ref,self.pointer)
        return tuple(_fraction(c) for c in QPOLY(result))

    def selected_raw(self,value):
        """Evaluate one canonical field element in its exact selected QQbar root.

        This exports a computed element without first introducing its several
        coefficient generators into a separate expression context. The field
        representation and selected embedding determine the value exactly.
        """
        coefficients=self.coefficients(value)
        polynomial=b.QQx_fmpq_poly(QPOLY([_q(c) for c in coefficients]))
        result=b.QQbar(0)
        # The dedicated one-generator evaluator retains x's minimal-polynomial
        # relation. Generic QQbar Horner arithmetic repeatedly computes
        # intermediate resultants and is unnecessarily costly here.
        b.libflint.qqbar_evaluate_fmpq_poly(result._ref,polynomial._ref,self.theta._ref)
        return result

    def selected_scalar(self,value,*,retain_generator=True):
        """Return an exact Real, retaining one shared primitive by default."""
        if not retain_generator or s._CA is None:
            return s.Real._from_raw(self.selected_raw(value),checked=True)
        coefficients=self.coefficients(value)
        if not hasattr(self,'_selected_scalar_generator'):
            self._selected_scalar_generator=s.Real._from_raw(self.theta,checked=True)
        result=s.Real(0)
        for coefficient in reversed(coefficients):
            result=result*self._selected_scalar_generator+coefficient
        return result

    def sign(self,value):
        if value.is_zero():return 0
        coefficients=self.coefficients(value)
        if coefficients in self._signs:return self._signs[coefficients]
        bits=128
        while True:
            if bits not in self._intervals:self._intervals[bits]=_raw_interval(self.theta,bits)
            lo,hi=_poly_interval(coefficients,self._intervals[bits],bits)
            if lo>0:result=1;break
            if hi<0:result=-1;break
            # A nonzero canonical field element cannot vanish in an embedding.
            # Its positive algebraic separation guarantees finite refinement.
            bits*=2
        self._signs[coefficients]=result
        return result

    def squarefree_factors(self,polynomial):
        polynomial=polynomial.monic()
        repeated=polynomial.gcd(polynomial.derivative())
        remaining=polynomial.divexact(repeated)
        multiplicity=1;factors=[]
        while len(remaining)>1:
            common=remaining.gcd(repeated)
            factor=remaining.divexact(common)
            if len(factor)>1:factors.append((factor.monic(),multiplicity))
            remaining=common
            repeated=repeated.divexact(common)
            multiplicity+=1
        return factors

    def sturm(self,polynomial):
        sequence=[polynomial,polynomial.derivative()]
        while len(sequence[-1]):
            remainder=-(sequence[-2]%sequence[-1])
            if not len(remainder):break
            leading=remainder[len(remainder)-1]
            # A positive rescaling leaves Sturm variations unchanged.
            positive_leading=leading if self.sign(leading)>0 else -leading
            remainder=remainder/positive_leading
            sequence.append(remainder)
        return sequence

    def endpoint_signs(self,sequence,point):
        point=self.K(_q(point))
        return [self.sign(polynomial(point)) for polynomial in sequence]

    def infinity_signs(self,sequence,positive):
        return [self.sign(polynomial[len(polynomial)-1])
                *((-1)**(len(polynomial)-1) if not positive else 1)
                for polynomial in sequence]


def _variations(signs):
    signs=[v for v in signs if v]
    return sum(a!=bb for a,bb in zip(signs,signs[1:]))


def _norm_polynomial(field,representations):
    degree=max(map(len,representations))-1
    coefficients=[QPOLY([_q(rep[j] if j<len(rep) else 0) for rep in representations])
                  for j in range(degree+1)]
    original=NESTED(coefficients)
    modulus=NESTED([QPOLY([_q(c)]) for c in field.minimal_polynomial])
    norm=modulus.resultant(original,algorithm="subresultant")
    if not len(norm):raise ArithmeticError("A nonzero field polynomial had zero norm")
    if len(norm)-1>field.degree*(len(representations)-1):
        raise ArithmeticError("The field norm exceeded its proved degree bound")
    return norm


def _isolate_norm_roots(norm):
    native=QBARPOLY([b.QQbar(c) for c in norm])
    roots,_=native.roots(domain=b.AA)
    roots=sorted(roots)
    bits=64
    while True:
        unit=Fraction(1,1<<bits)
        intervals=[(lo-unit,hi+unit) for lo,hi in (_raw_interval(v,bits) for v in roots)]
        if all(intervals[i][1]<intervals[i+1][0] for i in range(len(intervals)-1)):
            return roots,intervals,bits
        bits*=2


def _shared_real_roots(coefficients,*,with_evidence=False,progress=None,_original_raw=None,
                      allow_general=False):
    """Exact root list in one selected common field, or None for rational input.

    Multiplicities come from the original field polynomial. Norm multiplicities
    are deliberately ignored: different field embeddings can share a root.
    """
    original=(list(_original_raw) if _original_raw is not None
              else [s._qq(s._coerce(c)._v) for c in coefficients])
    while original and original[-1].is_zero():original.pop()
    if len(original)<2:return None
    if any(not b.libflint.qqbar_is_real(v._ref) for v in original):return None
    normalized=[value/original[-1] for value in original]
    if progress:progress("normalized",dict(coefficient_degrees=[len(_minpoly(v)[0])-1 for v in normalized]))
    data=quadratic_coefficient_field(normalized)
    if data is None and allow_general:
        from .exact_field_extension import common_coefficient_field
        data=common_coefficient_field(normalized,progress=progress)
    if data is None:return None
    theta,representations,embedding_evidence=data
    field=SelectedNumberField(theta)
    if progress:progress("coefficient_field",dict(degree=field.degree))
    polynomial=field.P([field.element(rep) for rep in representations])
    factors=field.squarefree_factors(polynomial)
    if progress:progress("squarefree_factors",dict(degrees=[len(p)-1 for p,_ in factors]))
    norm=_norm_polynomial(field,representations)
    if progress:progress("norm_polynomial",dict(degree=len(norm)-1))
    candidates,intervals,isolation_bits=_isolate_norm_roots(norm)
    if progress:progress("norm_roots_isolated",dict(real_roots=len(candidates),bits=isolation_bits))
    selected={};factor_records=[]
    for factor,multiplicity in factors:
        sequence=field.sturm(factor)
        total_expected=(_variations(field.infinity_signs(sequence,False))
                        -_variations(field.infinity_signs(sequence,True)))
        records=[];total_found=0
        for j,(lo,hi) in enumerate(intervals):
            left=field.endpoint_signs(sequence,lo)
            right=field.endpoint_signs(sequence,hi)
            count=_variations(left)-_variations(right)
            if count not in (0,1):
                raise ArithmeticError("A norm-root isolator contained multiple selected roots")
            records.append(dict(interval=[fraction_text(lo),fraction_text(hi)],
                                left_signs=left,right_signs=right,selected_count=count))
            if count:
                if j in selected:raise ArithmeticError("Distinct squarefree factors shared a selected root")
                selected[j]=multiplicity;total_found+=1
        if total_found!=total_expected:
            raise ArithmeticError("Selected-embedding Sturm count lost a real root")
        factor_records.append(dict(multiplicity=multiplicity,degree=len(factor)-1,
                                   total_real_roots=total_found,interval_counts=records))
        if progress:progress("factor_sturm_complete",dict(multiplicity=multiplicity,selected_real_roots=total_found))
    result=[(s.Real._from_raw(candidates[j],checked=True),selected[j]) for j in sorted(selected)]
    evidence=dict(method="one_exact_coefficient_field_norm_and_selected_embedding_sturm",
                  source_section="12.2",original_degree=len(original)-1,
                  field_degree=field.degree,norm_degree=len(norm)-1,
                  norm_degree_bound=field.degree*(len(original)-1),
                  norm_multiplicity_used=False,selected_embedding_preserved=True,
                  embedding=embedding_evidence,
                  primitive_minimal_polynomial=[integer_text(c) for c in field.minimal_polynomial],
                  primitive_root_index=field.root_index,
                  coefficient_representations=[[fraction_text(c) for c in rep] for rep in representations],
                  norm_coefficients=[fraction_text(_fraction(c)) for c in norm],
                  norm_root_isolation_bits=isolation_bits,squarefree_factors=factor_records,
                  number_of_distinct_real_roots=len(result))
    key=_signature(original)
    for (root,multiplicity),j in zip(result,sorted(selected)):
        record_key=(key,_signature([s._qq(root._v)]))
        _ROOT_RECORDS[record_key]=dict(
            common_field=evidence,selected_candidate_index=j,multiplicity=multiplicity,
            original_equation_membership="proved by exact Sturm count1 in an isolated norm-root interval")
        _ROOT_MODELS[record_key]=dict(theta=theta,representations=representations,
                                     field_degree=field.degree)
    return (result,evidence) if with_evidence else result


def shared_quadratic_real_roots(coefficients,*,with_evidence=False,progress=None,_original_raw=None):
    """Exact quadratic-field fast path; return None if it does not apply."""
    return _shared_real_roots(coefficients,with_evidence=with_evidence,progress=progress,
                              _original_raw=_original_raw,allow_general=False)


def shared_real_roots(coefficients,*,with_evidence=False,progress=None,_original_raw=None):
    """General finite common-field norm/Sturm solver for exact real coefficients."""
    return _shared_real_roots(coefficients,with_evidence=with_evidence,progress=progress,
                              _original_raw=_original_raw,allow_general=True)


def root_membership_witness(coefficients,root):
    """Return a retained exact original-equation witness, if this solver made it."""
    values=[s._qq(s._coerce(c)._v) for c in coefficients]
    while values and values[-1].is_zero():values.pop()
    return _ROOT_RECORDS.get((_signature(values),_signature([s._qq(s._coerce(root)._v)])))


def root_coefficient_model(coefficients,root):
    """Internal exact field objects behind a retained selected-root witness."""
    values=[s._qq(s._coerce(c)._v) for c in coefficients]
    while values and values[-1].is_zero():values.pop()
    return _ROOT_MODELS.get((_signature(values),_signature([s._qq(s._coerce(root)._v)])))
