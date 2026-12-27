"""Exact coefficient-field rebinding after selection of an algebraic root.

For a quadratic coefficient field the original equation has the form
F0(u)+theta*F1(u)=0. If F1(u) is nonzero, the selected theta equals the rational
polynomial -F0(u)/F1(u) in Q(u). More generally a linear gcd of the primitive's
minimal polynomial and F(u;T), over Q(u)[T], gives the same exact relation.
This module retains the verified relation in subsequent arithmetic instead of
reimporting theta as an independent generator. All unavailable cases keep their
original exact representation; unsuccessful bounded representation probes make
no mathematical decision and never replace an algebraic value.
"""
from fractions import Fraction
from math import isqrt

from . import exact_scalar as s
from .exact_numberfield import (b,QPOLY,_q,_fraction,_minpoly,_signature,_quadratic_data,
    _verified_representation,SelectedNumberField,root_coefficient_model)
from .integer_io import fraction_text

_RELATION_CACHE={}
_FRACTION_FREE_CACHE={}


def _linear_primitive_relation(minimal,representations):
    """Return a(X),b(X) with a(X)theta+b(X)=0 on the common zero set.

    Pseudo-remainders over Q[X][T] use only multiplication and subtraction.
    No coefficient-content division is performed, so specialization never
    invalidates the identity. If a selected a(u) vanishes the caller uses the
    full exact field gcd instead. This avoids several expensive inversions in
    Q(u) when the generic last nonconstant remainder is linear.
    """
    key=(tuple(minimal),tuple(tuple(rep) for rep in representations))
    if key in _FRACTION_FREE_CACHE:return _FRACTION_FREE_CACHE[key]
    first=[QPOLY([_q(c)]) for c in minimal]
    second=[QPOLY([_q(rep[j] if j<len(rep) else 0) for rep in representations])
            for j in range(max(map(len,representations)))]

    def trim(polynomial):
        while polynomial and polynomial[-1].is_zero():polynomial.pop()
        return polynomial

    def remainder(dividend,divisor):
        dividend=list(dividend)
        while len(dividend)>=len(divisor):
            shift=len(dividend)-len(divisor)
            leading=dividend[-1]
            dividend=[coefficient*divisor[-1] for coefficient in dividend]
            for index,coefficient in enumerate(divisor):
                dividend[index+shift]=dividend[index+shift]-leading*coefficient
            trim(dividend)
        return dividend

    trim(second)
    while len(second)>2:
        first,second=second,remainder(first,second)
    result=(second[1],second[0]) if len(second)==2 else None
    _FRACTION_FREE_CACHE[key]=result
    return result


class RootFieldRebinder:
    """A representation-only exact map into one selected root field."""
    def __init__(self,coefficients,root,*,progress=None,allow_general=True):
        def event(name,**data):
            if progress is not None:progress(name,data)
        self.root=s.Real(root);self.raw_root=s._qq(self.root._v)
        event('rebind_root_canonical')
        self.field=SelectedNumberField(self.raw_root)
        event('rebind_root_field_constructed',degree=self.field.degree)
        self.model=root_coefficient_model(coefficients,root)
        event('rebind_model_retrieved')
        self.theta=None;self.theta_element=None;self.theta_representation=None
        self._cache={}
        self.evidence={'method':'verified_original_equation_coefficient_field_rebinding',
            'selected_root_degree':self.field.degree,'theta_relation_available':False,
            'real_coordinates_rebound':0,'real_coordinates_unchanged':0,
            'exact_value_changed':False,'approximate_values_used':False}
        if self.model is None:
            self.evidence['reason']='no retained common-field root model';return
        if self.model['field_degree']!=2 and not allow_general:
            self.evidence['reason']='general coefficient-field rebinding disabled by representation policy';return
        self.theta=self.model['theta']
        representations=self.model['representations']
        cache_key=(self.field.minimal_polynomial,_signature([self.theta]),
                   tuple(tuple(rep) for rep in representations))
        cached=_RELATION_CACHE.get(cache_key)
        self.evidence['relation_from_cache']=cached is not None
        if cached is not None:
            representation,relation_evidence=cached
            self.evidence.update(relation_evidence)
            if representation is None:return
            self.theta_element=self.field.element(representation)
            event('rebind_relation_restored_from_cache')
        elif self.model['field_degree']==2:
            constant=self.field.P([self.field.K(_q(rep[0] if rep else 0)) for rep in representations])
            linear=self.field.P([self.field.K(_q(rep[1] if len(rep)>1 else 0)) for rep in representations])
            denominator=linear(self.field.generator)
            if denominator.is_zero():
                self.evidence['reason']='F1(u) is exactly zero; this norm root does not determine theta'
                _RELATION_CACHE[cache_key]=(None,{'reason':self.evidence['reason']})
                return
            self.theta_element=-constant(self.field.generator)/denominator
            self.evidence.update(relation_method='original_linear_primitive_equation',
                                 nonzero_denominator_proved_in_root_field=True)
        else:
            # F(u;T) is constructed in the one canonical native field Q(u).
            # Its gcd with m_theta(T) retains only coefficient embeddings
            # compatible with this exact root. A linear gcd determines theta;
            # a higher-degree gcd deliberately leaves the representation alone.
            minimal,_=_minpoly(self.theta)
            relation=_linear_primitive_relation(minimal,representations)
            event('rebind_fraction_free_relation_constructed',linear=relation is not None)
            if relation is not None:
                a,bpoly=relation
                denominator=self.field.element([_fraction(c) for c in a])
                if not denominator.is_zero():
                    numerator=self.field.element([_fraction(c) for c in bpoly])
                    self.theta_element=-numerator/denominator
                    self.evidence.update(relation_method='fraction_free_original_primitive_equation',
                        original_equation_gcd_degree=1,
                        nonzero_denominator_proved_in_root_field=True,
                        fraction_free_coefficient_degrees=[len(a)-1,len(bpoly)-1])
                    event('rebind_fraction_free_relation_specialized')
            if self.theta_element is None:
                field_degree=self.model['field_degree']
                equation_coefficients=[]
                for j in range(field_degree):
                    value=self.field.K(0)
                    for representation in reversed(representations):
                        value=value*self.field.generator+self.field.K(
                            _q(representation[j] if j<len(representation) else 0))
                    equation_coefficients.append(value)
                equation=self.field.P(equation_coefficients)
                primitive=self.field.P([self.field.K(_q(c)) for c in minimal])
                event('rebind_gcd_inputs_constructed')
                common=primitive.gcd(equation).monic()
                event('rebind_gcd_computed')
                degree=len(common)-1
                self.evidence.update(relation_method='original_primitive_equation_gcd',
                                     original_equation_gcd_degree=degree)
                if degree<1:
                    raise ArithmeticError('A retained root lost its coefficient-field embedding')
                if degree!=1:
                    self.evidence['reason']='The original equation leaves multiple primitive embeddings over this root'
                    _RELATION_CACHE[cache_key]=(None,{key:self.evidence[key] for key in
                        ('relation_method','original_equation_gcd_degree','reason')})
                    return
                self.theta_element=-common[0]/common[1]
        self.theta_representation=self.field.coefficients(self.theta_element)
        event('rebind_relation_coefficients_extracted')
        if not _verified_representation(self.theta,self.raw_root,self.theta_representation):
            raise ArithmeticError('The original equation did not preserve the selected theta embedding')
        event('rebind_selected_embedding_verified')
        self.evidence.update(theta_relation_available=True,
            theta_polynomial_in_root=[fraction_text(c) for c in self.theta_representation],
            theta_embedding_verified_exactly=True)
        _RELATION_CACHE[cache_key]=(self.theta_representation,{key:self.evidence[key] for key in
            ('relation_method','original_equation_gcd_degree','nonzero_denominator_proved_in_root_field')
            if key in self.evidence})

    def _active_value(self,element):
        representation=self.field.coefficients(element)
        base=s._C(self.root._v)
        result=s._C(0)
        for coefficient in reversed(representation):
            result=s._raw_binary(result,base,lambda a,bb:a*bb)
            result=s._raw_binary(result,s._C(coefficient),lambda a,bb:a+bb)
        return s.Real._from_raw(result,checked=True)

    def real(self,value):
        value=s.Real(value);raw=s._qq(value._v)
        key=_signature([raw])
        if key in self._cache:return self._cache[key]
        result=None
        if b.libflint.qqbar_is_rational(raw._ref):
            # Rational values already belong to every selected field.
            result=value
        elif (self.theta_element is not None and self.model['field_degree']==2
              and len(_minpoly(raw)[0])==3):
            center,variance,direction=_quadratic_data(self.theta)
            other_center,other_variance,other_direction=_quadratic_data(raw)
            ratio=other_variance/variance
            numerator,denominator=isqrt(ratio.numerator),isqrt(ratio.denominator)
            if numerator*numerator==ratio.numerator and denominator*denominator==ratio.denominator:
                slope=Fraction(numerator,denominator)*direction*other_direction
                intercept=other_center-slope*center
                if not _verified_representation(raw,self.theta,[intercept,slope]):
                    raise ArithmeticError('Quadratic-coordinate rebinding failed its exact embedding check')
                element=self.field.K(_q(intercept))+self.field.K(_q(slope))*self.theta_element
                result=self._active_value(element)
        elif self.theta_element is not None:
            from .exact_field_extension import verified_bounded_representation
            representation=verified_bounded_representation(raw,self.theta)
            if representation is not None:
                element=self.field.K(0)
                for coefficient in reversed(representation):
                    element=element*self.theta_element+self.field.K(_q(coefficient))
                result=self._active_value(element)
        if result is None:
            result=value;self.evidence['real_coordinates_unchanged']+=1
        else:
            self.evidence['real_coordinates_rebound']+=1
        self._cache[key]=result
        return result

    def apply(self,value):
        """Preserve shapes of exact scalars, matrices, lists, tuples and dicts."""
        from .exact_matrix import Matrix
        if isinstance(value,s.Complex):
            return s.Complex(self.real(value.real),self.real(value.imag))
        if isinstance(value,s.Real) or type(value) is int or isinstance(value,Fraction):
            return self.real(value)
        if isinstance(value,Matrix):
            return Matrix([[self.apply(value[i,j]) for j in range(value.cols)]
                           for i in range(value.rows)],cols=value.cols)
        if isinstance(value,list):return [self.apply(v) for v in value]
        if isinstance(value,tuple):return tuple(self.apply(v) for v in value)
        if isinstance(value,dict):return {key:self.apply(v) for key,v in value.items()}
        raise TypeError('Expected exact algebraic values or their finite matrix/container structure')


def rebind_to_selected_root(values,coefficients,root,*,allow_general=True):
    """Return exactly equal values and explicit field-embedding evidence."""
    rebinder=RootFieldRebinder(coefficients,root,allow_general=allow_general)
    rebound=rebinder.apply(values)
    return rebound,dict(rebinder.evidence)
