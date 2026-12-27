"""Small scalar, vector and matrix expressions in a shared selected field.

All representations are exact. Canonical QQbar values provide selected
embeddings; native number-field elements carry their proved relations through
arithmetic. Positive-root adjunction is explicit. No coefficient, rank, sign
or root is replaced by a numerical estimate.
"""
from __future__ import annotations

from . import exact_scalar as s
from .exact_numberfield import (
    b,_q,_fraction,_signature,SelectedNumberField,quadratic_coefficient_field,
)
from .exact_field_extension import common_coefficient_field
from .exact_matrix import Matrix,as_matrix
from .exact_kernel import _add,_mul


class JointRealField:
    """Named selected real values and their native common-field elements."""
    def __init__(self,values,*,progress=None,_raw=False):
        self.progress=progress
        self._event('joint_values_canonicalization_started',count=len(values))
        names=list(values)
        unique=[];indices={};mapping=[]
        for index,name in enumerate(names):
            value=values[name] if _raw else s._qq(s.Real(values[name])._v)
            if not b.libflint.qqbar_is_real(value._ref):
                raise ValueError('A joint real field requires real selected inputs')
            key=_signature([value])
            if key not in indices:
                indices[key]=len(unique);unique.append(value)
            mapping.append(indices[key])
            self._event('joint_value_canonicalized',index=index,name=str(name),
                        degree=len(key[0][0])-1)
        common=quadratic_coefficient_field(unique)
        if common is None:
            common=common_coefficient_field(unique,progress=progress)
        if common is None:
            self.field=None;self.domain=b.QQ
            elements=[self.domain(value) for value in unique]
            field_evidence=dict(method='exact_rational_field',all_embeddings_verified_exactly=True)
        else:
            theta,representations,field_evidence=common
            self.field=SelectedNumberField(theta);self.domain=self.field.K
            elements=[self.field.element(rep) for rep in representations]
        self.values={name:elements[index] for name,index in zip(names,mapping)}
        self.evidence=dict(method='shared_selected_real_number_field',
            field_degree=self.degree,field_construction=field_evidence,
            exact_value_changed=False,approximate_values_used=False)
        self._event('joint_values_field_completed',degree=self.degree)

    def _event(self,event_name,**data):
        if self.progress is not None:self.progress(event_name,data)

    @classmethod
    def from_raw(cls,values,*,progress=None):
        return cls(values,progress=progress,_raw=True)

    @property
    def degree(self):
        return self.field.degree if self.field is not None else 1

    def raw(self,value):
        return self.field.selected_raw(value) if self.field is not None else b.QQbar(value)

    def export(self,value):
        return self.field.selected_scalar(value) if self.field is not None else s.Real(_fraction(value))

    def sign(self,value):
        return self.field.sign(value) if self.field is not None else int(value>0)-int(value<0)

    def positive_roots(self,radicands):
        """Adjoin prescribed nonnegative square roots; return a new context.

        The returned ``values`` contains every previous named value and each
        supplied root name, all rebound to the same verified selected field.
        Names must be fresh. Zero roots remain zero exactly.
        """
        if set(radicands)&set(self.values):
            raise ValueError('Adjoined root names must be fresh')
        roots={}
        for name,value in radicands.items():
            self._event('joint_positive_root_canonicalization_started',name=str(name))
            selected=self.raw(value)
            if selected<0:raise ValueError('A selected positive square root has negative radicand')
            roots[name]=selected.sqrt()
            self._event('joint_positive_root_selected',name=str(name))
        primitive_key=('__exact_joint__','selected_input_primitive')
        if primitive_key in roots:raise ValueError('Reserved internal primitive key')
        requested=dict(roots)
        if self.field is not None:requested[primitive_key]=self.field.theta
        result=JointRealField.from_raw(requested,progress=self.progress)
        primitive=result.values.pop(primitive_key) if self.field is not None else None
        transferred={}
        for name,value in self.values.items():
            if self.field is None:
                transferred[name]=result.domain(value)
            else:
                converted=result.domain(0)
                for coefficient in reversed(self.field.coefficients(value)):
                    converted=converted*primitive+result.domain(_q(coefficient))
                transferred[name]=converted
        transferred.update(result.values)
        result.values=transferred
        result.evidence['positive_root_adjunction']=dict(
            input_field_degree=self.degree,names=[str(name) for name in radicands],
            all_roots_selected_nonnegative=True)
        return result


class QuadraticRadicalAlgebra:
    """Finite polynomial algebra for selected positive roots over a real field.

    This algebra need not be a field: a root can already belong to the base
    field. Therefore a zero coefficient vector proves zero, while a nonzero
    vector makes *no* claim about its selected evaluation. No source branch is
    decided by formal nonzeroness. All root values are exact positive QQbar
    roots, and only base-field divisions are supported.
    """
    def __init__(self,context,radicands):
        self.context=context;self.names=list(radicands)
        if len(self.names)>4:raise ValueError('The source radical algebra has at most four generators')
        self.radicands=[radicands[name] for name in self.names]
        self.raw_roots=[];self._roots=None
        for name,value in zip(self.names,self.radicands):
            context._event('selected_radical_started',name=str(name))
            raw=context.raw(value)
            if raw<0:raise ValueError('A prescribed real radical has a negative radicand')
            self.raw_roots.append(raw.sqrt())
            context._event('selected_radical_completed',name=str(name))
        self.size=1<<len(self.names)
        self.zero=context.domain(0)

    def constant(self,value):
        if isinstance(value,_RadicalElement):
            if value.algebra is not self:raise ValueError('Different exact radical algebras')
            return value
        coefficients=[self.zero]*self.size
        coefficients[0]=self.context.domain(value)
        return _RadicalElement(self,coefficients)

    def generator(self,name):
        coefficients=[self.zero]*self.size
        coefficients[1<<self.names.index(name)]=self.context.domain(1)
        return _RadicalElement(self,coefficients)

    def evaluate_raw(self,value):
        value=self.constant(value);total=b.QQbar(0)
        for mask,coefficient in enumerate(value.coefficients):
            if coefficient.is_zero():continue
            term=self.context.raw(coefficient)
            for index,root in enumerate(self.raw_roots):
                if mask&(1<<index):term=term*root
            total=total+term
        return total

    def prove_zero(self,value):
        value=self.constant(value)
        if all(coefficient.is_zero() for coefficient in value.coefficients):return True
        # Formal nonzero is only inconclusive when the radicals are related.
        # The exact selected evaluation remains a total fallback predicate.
        return bool(self.evaluate_raw(value).is_zero())

    def export(self,value):
        value=self.constant(value)
        if s._CA is None:return s.Real._from_raw(self.evaluate_raw(value),checked=True)
        if self._roots is None:
            self._roots=[s.Real._from_raw(root,checked=True) for root in self.raw_roots]
        total=s.Real(0)
        for mask,coefficient in enumerate(value.coefficients):
            if coefficient.is_zero():continue
            term=self.context.export(coefficient)
            for index,root in enumerate(self._roots):
                if mask&(1<<index):term=term*root
            total=total+term
        return total


class _RadicalElement:
    __slots__=('algebra','coefficients')
    def __init__(self,algebra,coefficients):
        self.algebra=algebra;self.coefficients=tuple(coefficients)
    def __add__(self,other):
        other=self.algebra.constant(other)
        return _RadicalElement(self.algebra,[a+c for a,c in zip(self.coefficients,other.coefficients)])
    __radd__=__add__
    def __neg__(self):return _RadicalElement(self.algebra,[-a for a in self.coefficients])
    def __sub__(self,other):return self+-self.algebra.constant(other)
    def __rsub__(self,other):return self.algebra.constant(other)+-self
    def __mul__(self,other):
        other=self.algebra.constant(other);algebra=self.algebra
        result=[algebra.zero]*algebra.size
        for i,a in enumerate(self.coefficients):
            if a.is_zero():continue
            for j,c in enumerate(other.coefficients):
                if c.is_zero():continue
                coefficient=a*c
                for k,radicand in enumerate(algebra.radicands):
                    if (i&j)&(1<<k):coefficient=coefficient*radicand
                result[i^j]=result[i^j]+coefficient
        return _RadicalElement(algebra,result)
    __rmul__=__mul__
    def __truediv__(self,other):
        other=self.algebra.constant(other)
        if any(not c.is_zero() for c in other.coefficients[1:]):
            raise TypeError('Radical reciprocals must be rationalized exactly first')
        denominator=other.coefficients[0]
        if denominator.is_zero():raise ZeroDivisionError('Zero exact base-field denominator')
        return _RadicalElement(self.algebra,[a/denominator for a in self.coefficients])


def joint_field_product(*matrices,progress=None,with_evidence=False):
    """Evaluate an unchanged small matrix product in one selected field."""
    matrices=[as_matrix(matrix) for matrix in matrices]
    if not matrices:raise ValueError('An exact matrix product needs at least one factor')
    if any(matrix.rows>4 or matrix.cols>4 for matrix in matrices):
        raise ValueError('The joint exact matrix product is restricted to order at most four')
    for left,right in zip(matrices,matrices[1:]):
        if left.cols!=right.rows:raise ValueError('Incompatible exact matrix product dimensions')
    coordinates={}
    for index,matrix in enumerate(matrices):
        for i in range(matrix.rows):
            for j in range(matrix.cols):
                coordinates[index,i,j,0]=matrix[i,j].real
                coordinates[index,i,j,1]=matrix[i,j].imag
    field=JointRealField(coordinates,progress=progress)
    values=field.values
    entries=[[(values[0,i,j,0],values[0,i,j,1]) for j in range(matrices[0].cols)]
             for i in range(matrices[0].rows)]
    zero=(field.domain(0),field.domain(0))
    for index,matrix in enumerate(matrices[1:],1):
        current=[]
        for row in entries:
            out=[]
            for j in range(matrix.cols):
                total=zero
                for k,entry in enumerate(row):
                    total=_add(total,_mul(entry,(values[index,k,j,0],values[index,k,j,1])))
                out.append(total)
            current.append(out)
        entries=current
        field._event('joint_matrix_factor_multiplied',factor_index=index)
    result=Matrix([[field.export(a) if c.is_zero() else s.Complex(field.export(a),field.export(c))
                    for a,c in row] for row in entries],cols=matrices[-1].cols)
    evidence=dict(field.evidence,factor_count=len(matrices),matrix_order_preserved=True)
    return (result,evidence) if with_evidence else result


def joint_midpoint_axis(first,second,raw_Q,*,progress=None,with_evidence=False):
    """Evaluate the source midpoint formula from its unchanged raw invariants.

    Premises are checked exactly in the native field: the Gram vectors have
    the same nonzero norm and the same projection on the nonzero quaternion
    vector. The real part of the prescribed circle half-root is reconstructed
    as the nonnegative square root of (1+Re(z_d^4))/2, including both poles.
    This avoids importing a previously expanded copy of that same radical.
    """
    first=list(first);second=list(second);raw_Q=list(raw_Q)
    if len(first)!=3 or len(second)!=3 or len(raw_Q)!=4:
        raise ValueError('The midpoint formula requires two three-vectors and one quaternion')
    coordinates={('f',i):value for i,value in enumerate(first)}
    coordinates.update({('g',i):value for i,value in enumerate(second)})
    coordinates.update({('q',i):value for i,value in enumerate(raw_Q)})
    context=JointRealField(coordinates,progress=progress)
    def unpack(ctx):
        return ([ctx.values['f',i] for i in range(3)],
                [ctx.values['g',i] for i in range(3)],
                [ctx.values['q',i] for i in range(4)])
    def dot(a,c,ctx):return sum((x*y for x,y in zip(a,c)),ctx.domain(0))
    def cross(a,c):return [a[1]*c[2]-a[2]*c[1],a[2]*c[0]-a[0]*c[2],a[0]*c[1]-a[1]*c[0]]
    def scale(a,c):return [x*c for x in a]
    def add(a,c):return [x+y for x,y in zip(a,c)]
    f,g,q=unpack(context)
    G=dot(f,f,context);B=dot(q[1:],q[1:],context);A=dot(f,q[1:],context)
    if G.is_zero() or B.is_zero():raise ValueError('Source raw directions must be nonzero')
    if dot(g,g,context)!=G:raise ValueError('Source Gram norms differ')
    if dot(g,q[1:],context)!=A:raise ValueError('Source original-root common projection fails')
    D=G*B-A*A
    c_squared=(context.domain(1) if D.is_zero()
               else (D+B*dot(f,g,context)-A*A)/(2*D))
    # Rationalize only known nonzero reciprocals. This avoids deciding
    # primitive membership of every normalization radical before evaluating
    # this fixed expression. All branch tests stay in the exact base field.
    Q_squared=dot(q,q,context)
    antipodal_zero=c_squared.is_zero() and A.is_zero()
    roots={} if antipodal_zero else {'Q_norm':Q_squared}
    if c_squared.is_zero() and not antipodal_zero:roots['axis_norm']=B
    elif c_squared!=1 and not antipodal_zero:roots['half_circle_real']=c_squared
    algebra=QuadraticRadicalAlgebra(context,roots)
    const=algebra.constant
    f=[const(x) for x in f];g=[const(x) for x in g];q=[const(x) for x in q]
    qv=q[1:]
    if antipodal_zero:
        numerator=add(scale(f,B),scale(cross(qv,f),q[0]))
        vector=scale(numerator,-1)
        denominator_squared=B*G*Q_squared
        branch='antipodal_zero_projection'
    else:
        Q_norm=algebra.generator('Q_norm')
        if c_squared==1:
            halfway=f;branch='coincident_projected_directions'
        elif c_squared.is_zero():
            axis_inverse=algebra.generator('axis_norm')/B
            halfway=add(scale(qv,A/B),scale(cross(qv,f),-axis_inverse))
            branch='antipodal_nonzero_projection'
        else:
            c=algebra.generator('half_circle_real')
            numerator=add(scale(add(f,g),B),scale(qv,2*(c-1)*A))
            halfway=scale(numerator,(c/c_squared)/(2*B))
            branch='generic_principal_half_circle'
        numerator=add(add(scale(halfway,q[0]),scale(cross(qv,halfway),-1)),
                      scale(qv,(Q_norm-q[0])*(A/B)))
        vector=numerator
        denominator_squared=G*Q_squared
    squared_norm=sum((value*value for value in vector),const(0))
    if not algebra.prove_zero(squared_norm-denominator_squared):
        raise ArithmeticError('Native exact midpoint axis is not unit length')
    denominator=s.Real._from_raw(context.raw(denominator_squared).sqrt(),checked=True)
    result=[]
    for index,value in enumerate(vector):
        context._event('joint_midpoint_coordinate_export_started',coordinate_index=index)
        result.append(algebra.export(value)/denominator)
        context._event('joint_midpoint_coordinate_export_completed',coordinate_index=index)
    evidence=dict(context.evidence,source_branch=branch,
        common_projection_verified_in_selected_field=True,
        equal_gram_norm_verified_in_selected_field=True,
        positive_half_circle_root_preserved=True,unit_axis_verified_in_selected_field=True,
        normalization_representation='finite exact quadratic radical algebra over the selected input field',
        radical_count=len(roots),formal_nonzero_used_for_source_branch=False,
        final_common_positive_denominator_retained=True,
        normalized_identity_proved_before_positive_root_division=True)
    context._event('joint_midpoint_completed',branch=branch)
    return (result,evidence) if with_evidence else result
