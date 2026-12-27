"""Finite exact common-field construction for selected algebraic coefficients.

Successful bounded linear-dependence probes are independently checked by
FLINT's exact selected-embedding predicate. Failure invokes exact factorization
over an explicitly supplied number field. Primitive elements are sought over a
proved finite integer set. No numerical factor choice or guessed embedding is
accepted; SymPy's heuristic ``primitive_element/_choose_factor`` path is not
used.
"""
from __future__ import annotations

from fractions import Fraction
from math import comb,gcd,lcm
import ctypes

from . import exact_scalar as s
from .exact_numberfield import (b,QPOLY,_q,_fraction,_minpoly,
                                _signature,_verified_representation,
                                SelectedNumberField)

b.libflint.qqbar_express_in_field.argtypes=(
    ctypes.POINTER(b.fmpq_poly_struct),ctypes.POINTER(b.qqbar_struct),
    ctypes.POINTER(b.qqbar_struct),b.c_slong,ctypes.c_int,b.c_slong)
b.libflint.qqbar_express_in_field.restype=ctypes.c_int


def _rational_rep(value):
    return [_fraction(b.QQ(value))]


def verified_bounded_representation(value,theta):
    """A finite exact-checked precision list; failure proves no nonmembership.

    Intermediate doublings avoid jumping from a short probe directly to a
    very large height-based maximum. The maximum and exact fallback remain
    unchanged, and every successful representation is independently checked.
    """
    if b.libflint.qqbar_is_rational(value._ref):return _rational_rep(value)
    if value==theta:return [Fraction(0),Fraction(1)]
    target_polynomial,_=_minpoly(value)
    field_polynomial,_=_minpoly(theta)
    d=len(field_polynomial)-1
    if d%(len(target_polynomial)-1):return None
    height=max(abs(v).bit_length() for v in target_polynomial+field_polynomial)
    maximum=max(512,4*(d+1)*(height+32))
    precisions=[];precision=256
    while precision<maximum:
        precisions.append(precision);precision*=2
    precisions.append(maximum)
    for precision in precisions:
        representation=b.QQx_fmpq_poly()
        success=b.libflint.qqbar_express_in_field(
            representation._ref,theta._ref,value._ref,0,0,precision)
        if success:
            coefficients=[_fraction(c) for c in QPOLY(representation)]
            if not _verified_representation(value,theta,coefficients):
                raise ArithmeticError("A field-expression probe failed exact independent validation")
            return coefficients
    return None


def candidate_degree_nonmembership(value,theta,*,progress=None):
    """Prove a negative membership by the exact degree of ``theta+value``.

    If value belongs to Q(theta), so does this selected sum, and its minimal
    polynomial degree must divide [Q(theta):Q]. A nondividing degree is an
    exact obstruction. A dividing degree is deliberately inconclusive: a
    different subfield can have the same degree. The selected sum is returned
    for reuse as the original integer-one primitive candidate.
    """
    if progress is not None:
        progress('common_field_degree_witness_addition_started',{})
    candidate=theta+value
    old_degree=len(_minpoly(theta)[0])-1
    candidate_degree=len(_minpoly(candidate)[0])-1
    obstructed=old_degree%candidate_degree!=0
    evidence=dict(method='exact_selected_sum_degree_nonmembership',
        original_field_degree=old_degree,selected_sum_degree=candidate_degree,
        degree_divisibility_obstruction=obstructed,
        dividing_degree_is_inconclusive=True,
        approximate_values_used=False)
    if progress is not None:
        progress('common_field_degree_witness_addition_completed',evidence)
    return obstructed,candidate,evidence


def candidate_primitive_representations(theta,beta,candidate,integer=1,*,progress=None):
    """Recover both selected generators from the original candidate equation.

    In K=Q(candidate), the selected old theta is a common root of
    minpoly_theta(T) and k**d*minpoly_beta((candidate-T)/k). Exact
    pseudo-remainders preserve those common roots. Rational-content
    normalization removes coefficient growth without a number-field inverse;
    only a final linear relation needs one such inverse. Both selected
    embeddings are independently verified before returning representations.

    A last relation of degree greater than one is inconclusive and returns
    None. The caller retains its complete original membership fallback and
    finite integer-candidate order. No source algebraic value is changed.
    """
    if not isinstance(integer,int) or isinstance(integer,bool) or integer==0:
        raise ValueError('The primitive candidate uses a nonzero exact integer')
    def event(name,**data):
        if progress is not None:progress('common_field_'+name,data)
    field=SelectedNumberField(candidate);K=field.K
    old_polynomial,_=_minpoly(theta)
    beta_polynomial,_=_minpoly(beta);degree=len(beta_polynomial)-1
    event('candidate_relation_field_ready',degree=field.degree)
    first=[K(_q(c)) for c in old_polynomial]
    powers=[K(1)]
    for _ in range(degree):powers.append(powers[-1]*field.generator)
    second=[]
    for ell in range(degree+1):
        value=K(0)
        for j in range(ell,degree+1):
            coefficient=beta_polynomial[j]*comb(j,ell)*((-1)**ell)*(integer**(degree-j))
            value+=K(_q(coefficient))*powers[j-ell]
        second.append(value)

    def trim(values):
        while values and values[-1].is_zero():values.pop()
        return values
    def primitive(values):
        values=trim(list(values))
        if not values:return values
        numerator_gcd=0;denominator_lcm=1
        for value in values:
            for rational in field.coefficients(value):
                numerator_gcd=gcd(numerator_gcd,abs(rational.numerator))
                denominator_lcm=lcm(denominator_lcm,rational.denominator)
        if numerator_gcd==0:raise ArithmeticError('A nonzero field polynomial lost its rational coefficients')
        content=K(_q(Fraction(numerator_gcd,denominator_lcm)))
        return [value/content for value in values]
    def remainder(dividend,divisor):
        result=list(dividend)
        while len(result)>=len(divisor):
            shift=len(result)-len(divisor);leading=result[-1]
            result=[value*divisor[-1] for value in result]
            for index,value in enumerate(divisor):
                result[index+shift]=result[index+shift]-leading*value
            trim(result)
        return primitive(result)
    first,second=primitive(first),primitive(second);steps=[]
    while len(second)>2:
        degrees=[len(first)-1,len(second)-1]
        event('candidate_relation_remainder_started',step=len(steps),degrees=degrees)
        first,second=second,remainder(first,second)
        steps.append([*degrees,len(second)-1])
        event('candidate_relation_remainder_completed',step=len(steps)-1,degree=len(second)-1)
    relation=second if second else first
    if len(relation)!=2:
        return None,dict(method='exact_fraction_free_primitive_candidate_relation',
            linear_relation_available=False,last_relation_degree=len(relation)-1,
            remainder_degrees=steps,complete_membership_fallback_required=True)
    event('candidate_relation_linear_inverse_started')
    old=-relation[0]/relation[1]
    beta_element=(field.generator-old)/K(integer)
    old_rep=field.coefficients(old);beta_rep=field.coefficients(beta_element)
    event('candidate_relation_coordinates_extracted')
    if not _verified_representation(theta,candidate,old_rep):
        raise ArithmeticError('The candidate relation changed the selected original primitive')
    if not _verified_representation(beta,candidate,beta_rep):
        raise ArithmeticError('The candidate relation changed the selected new coefficient')
    event('candidate_relation_selected_embeddings_verified')
    return (old_rep,beta_rep),dict(method='exact_fraction_free_primitive_candidate_relation',
        linear_relation_available=True,last_relation_degree=1,candidate_degree=field.degree,
        remainder_degrees=steps,rational_content_normalization_only=True,
        original_candidate_equation_retained=True,
        both_selected_embeddings_independently_verified=True,
        approximate_values_used=False)


def _sympy_rational(value):
    numerator=value.numerator;denominator=value.denominator
    if callable(numerator):numerator=numerator()
    if callable(denominator):denominator=denominator()
    return Fraction(int(numerator),int(denominator))


class ExactFieldMembership:
    """Polynomial factorization in an abstract field, selected by exact equality."""
    def __init__(self,theta):
        import sympy as sp
        self.sp=sp;self.theta=theta;self.symbol=sp.Symbol("t")
        coefficients,index=_minpoly(theta)
        polynomial=sp.Poly.from_list(list(reversed(coefficients)),self.symbol,domain=sp.QQ)
        # FLINT PolynomialRootIndexed puts real roots first, in decreasing order;
        # SymPy CRootOf puts the real roots first in increasing order. Verify the
        # resulting selected real interval, rather than trusting an approximation.
        real_count=int(polynomial.count_roots(-sp.oo,sp.oo))
        if not 1<=index<=real_count:
            raise ValueError("A selected real primitive element was required")
        selected_index=real_count-index
        root=sp.CRootOf(polynomial.as_expr(),selected_index)
        # CRootOf may return an exact scaled expression such as
        # 2*CRootOf(t**4-10*t**2+1,3), rather than a bare ComplexRootOf.
        # Isolate the ORIGINAL minimal polynomial directly; an expression's
        # private _get_interval is neither guaranteed to exist nor necessarily
        # an interval in the original variable. All intervals below are exact
        # rational Sturm isolators, ordered increasingly by SymPy's polynomial
        # API, and the independently selected FLINT value is checked in them.
        intervals=polynomial.intervals()
        if len(intervals)!=real_count or any(multiplicity!=1 for _,multiplicity in intervals):
            raise ArithmeticError('The selected minimal polynomial did not have simple real isolators')
        endpoints,_=intervals[selected_index]
        lo,hi=map(_sympy_rational,endpoints)
        enclosed=(theta==b.QQbar(_q(lo)) if lo==hi else
                  theta>b.QQbar(_q(lo)) and theta<b.QQbar(_q(hi)))
        if not enclosed:
            raise ArithmeticError("The exact primitive-element embedding did not match its isolator")
        # A supplied (minimal polynomial, selected root) tuple bypasses SymPy's
        # primitive_element and numeric _choose_factor convenience algorithms.
        # A short symbolic alias prevents SymPy's normal DomainError messages
        # from trying to print a >4300-digit minimal polynomial. This changes
        # no algebraic value or embedding and avoids global digit-limit edits.
        self.domain=sp.QQ.algebraic_field((polynomial,root),alias=sp.Symbol('selected_theta'))
        self._factors={}

    def representation(self,value):
        if b.libflint.qqbar_is_rational(value._ref):return _rational_rep(value)
        coefficients,_=_minpoly(value)
        if coefficients not in self._factors:
            polynomial=self.sp.Poly.from_list(list(reversed(coefficients)),self.symbol,
                                             domain=self.domain)
            _,factors=polynomial.factor_list()
            representations=[]
            for factor,_ in factors:
                if factor.degree()!=1:continue
                leading,constant=factor.rep.to_list()
                representation=(-constant/leading).to_list()
                representations.append([_sympy_rational(c) for c in reversed(representation)])
            self._factors[coefficients]=representations
        for representation in self._factors[coefficients]:
            if _verified_representation(value,self.theta,representation):return representation
        # All exact linear factors were enumerated. No one represents this
        # selected value, so it is outside the field in the selected embedding.
        return None


def common_coefficient_field(values,*,use_bounded_probes=True,progress=None):
    """Return theta, all rational representations and a finite-construction trace.

    For K=Q(theta,beta) of degree at most N, at most N(N-1)/2 values of k can
    identify two distinct embeddings of theta+k beta. The listed N(N-1)/2+1
    positive integers therefore contain a primitive element. Membership is
    proved by exact linear factors, never by approximate closeness.
    """
    values=list(values)
    irrational=[(i,v) for i,v in enumerate(values)
                if not b.libflint.qqbar_is_rational(v._ref)]
    if not irrational:return None
    index,theta=min(irrational,key=lambda item:(-(len(_minpoly(item[1])[0])-1),
                    max(abs(c).bit_length() for c in _minpoly(item[1])[0]),item[0]))
    combination=[0]*len(values);combination[index]=1
    trace=[];contexts={};memberships={};first_candidates={}
    representations_by_value={_signature([v]):_rational_rep(v) for v in values
                              if b.libflint.qqbar_is_rational(v._ref)}
    representations_by_value[_signature([theta])]=[Fraction(0),Fraction(1)]

    def event(name,**data):
        if progress is not None:progress(name,data)

    def membership(value,generator,*,degree_witness=False):
        complete_key=_signature([generator,value])
        if complete_key in memberships:
            representation,method=memberships[complete_key]
            return (None if representation is None else list(representation)),method
        if degree_witness:
            obstructed,candidate,evidence=candidate_degree_nonmembership(
                value,generator,progress=progress)
            first_candidates[complete_key]=candidate
            if obstructed:
                method=evidence['method']
                memberships[complete_key]=(None,method)
                return None,method
        if use_bounded_probes:
            representation=verified_bounded_representation(value,generator)
            if representation is not None:
                method="exact_verified_bounded_probe"
                memberships[complete_key]=(tuple(representation),method)
                return representation,method
        key=_signature([generator])
        if key not in contexts:contexts[key]=ExactFieldMembership(generator)
        representation=contexts[key].representation(value)
        method="exact_number_field_factorization"
        memberships[complete_key]=(None if representation is None else tuple(representation),method)
        return representation,method

    for coefficient_index,beta in irrational:
        event('common_field_membership_started',coefficient_index=coefficient_index,
              generator_degree=len(_minpoly(theta)[0])-1,
              coefficient_degree=len(_minpoly(beta)[0])-1)
        beta_key=_signature([beta])
        if beta_key in representations_by_value:
            representation=representations_by_value[beta_key]
            method='retained_verified_field_representation'
        else:
            representation,method=membership(beta,theta,degree_witness=True)
        event('common_field_membership_completed',coefficient_index=coefficient_index,
              included=representation is not None,method=method)
        if representation is not None:
            representations_by_value[beta_key]=representation
            trace.append(dict(coefficient_index=coefficient_index,action="already_in_field",method=method))
            continue
        degree_a=len(_minpoly(theta)[0])-1;degree_b=len(_minpoly(beta)[0])-1
        upper=degree_a*degree_b
        candidate_count=upper*(upper-1)//2+1
        for k in range(1,candidate_count+1):
            event('common_field_primitive_candidate_started',coefficient_index=coefficient_index,
                  candidate_integer=k,finite_candidate_count=candidate_count)
            candidate_key=_signature([theta,beta])
            cached_candidate=first_candidates.get(candidate_key) if k==1 else None
            event('common_field_candidate_addition_started',coefficient_index=coefficient_index,
                  candidate_integer=k,retained_first_candidate_reused=cached_candidate is not None)
            candidate=(cached_candidate if cached_candidate is not None
                       else theta+b.QQbar(k)*beta)
            event('common_field_candidate_addition_completed',coefficient_index=coefficient_index,
                  candidate_integer=k,candidate_degree=len(_minpoly(candidate)[0])-1)
            relation,relation_evidence=candidate_primitive_representations(
                theta,beta,candidate,k,progress=progress)
            if relation is not None:
                old_rep,beta_rep=map(list,relation)
                old_method=beta_method=relation_evidence['method']
                memberships[_signature([candidate,theta])]=(tuple(old_rep),old_method)
                memberships[_signature([candidate,beta])]=(tuple(beta_rep),beta_method)
            else:
                old_rep=beta_rep=None
            event('common_field_candidate_old_embedding_started',coefficient_index=coefficient_index,
                  candidate_integer=k)
            if old_rep is None:old_rep,old_method=membership(theta,candidate)
            event('common_field_candidate_old_embedding_completed',coefficient_index=coefficient_index,
                  candidate_integer=k,included=old_rep is not None,method=old_method)
            if old_rep is None:continue
            event('common_field_candidate_new_embedding_started',coefficient_index=coefficient_index,
                  candidate_integer=k)
            if beta_rep is None:beta_rep,beta_method=membership(beta,candidate)
            event('common_field_candidate_new_embedding_completed',coefficient_index=coefficient_index,
                  candidate_integer=k,included=beta_rep is not None,method=beta_method)
            if beta_rep is None:continue
            # Transport every established coordinate through the *verified*
            # old-generator embedding. This is exact polynomial composition
            # modulo the new minimal polynomial, not another LLL search.
            modulus=QPOLY([_q(c) for c in _minpoly(candidate)[0]])
            old_polynomial=QPOLY([_q(c) for c in old_rep])
            transported={}
            for key,previous_representation in representations_by_value.items():
                polynomial=QPOLY([])
                for coefficient in reversed(previous_representation):
                    polynomial=(polynomial*old_polynomial+QPOLY([_q(coefficient)]))%modulus
                transported[key]=[_fraction(c) for c in polynomial]
            transported[beta_key]=beta_rep
            representations_by_value=transported
            theta=candidate;combination[coefficient_index]+=k
            trace.append(dict(coefficient_index=coefficient_index,action="adjoined_exactly",
                              chosen_integer=k,finite_candidate_count=candidate_count,
                              previous_degree=degree_a,new_coefficient_degree=degree_b,
                              resulting_degree=len(_minpoly(theta)[0])-1,
                              old_embedding_method=old_method,new_embedding_method=beta_method,
                              candidate_relation=relation_evidence,
                              existing_coordinates_transported_exactly=len(transported)-1))
            break
        else:
            raise ArithmeticError("The finite primitive-element theorem bound was exhausted")
    representations=[]
    for value in values:
        representation=representations_by_value.get(_signature([value]))
        if representation is None:representation,_=membership(value,theta)
        if representation is None:
            raise ArithmeticError("A coefficient disappeared from its proved common field")
        if not _verified_representation(value,theta,representation):
            raise ArithmeticError("A final coefficient embedding was not exact")
        representations.append(representation)
    selected=sum((b.QQbar(k)*v for k,v in zip(combination,values)),b.QQbar(0))
    if selected!=theta:raise ArithmeticError("Primitive generator linear-combination witness failed")
    return theta,representations,dict(method="finite_exact_primitive_element_construction",
        generator_linear_combination=combination,trace=trace,
        bounded_probes_used=bool(use_bounded_probes),all_embeddings_verified_exactly=True,
        heuristic_factor_selection_used=False)
