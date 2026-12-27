"""Selected real algebraic expression DAG for late source recovery.

Arithmetic constructs immutable shared expressions, not expanded Calcium
fields. Directed Arb/Acb enclosures prove separated decisions. Inconclusive
zero/sign/floor decisions use the existing unlimited exact QQbar backend on
the identical expression. No midpoint, tolerance or formal nonzero test is an
acceptance rule. Selected positive square-root premises remain explicit.

The only additional native bindings are the public FLINT 3.6.0 arb.h
``arb_is_finite`` and ``arb_get_interval_fmpz_2exp`` functions. Their signatures
were checked against work/exact_sources/flint_v3_6_0_arb.h; the installed
version and element-size checks are inherited from exact_scalar and repeated
for the Arb/Acb contexts below.
"""
from __future__ import annotations

from collections import Counter
import ctypes
from fractions import Fraction
from math import isqrt
from types import MappingProxyType

from author_qis import exact_scalar as scalar
from author_qis.integer_io import integer_text, integer_value, fraction_text, fraction_value

b=scalar._backend
b.libflint.arb_is_finite.argtypes=(ctypes.POINTER(b.arb_struct),)
b.libflint.arb_is_finite.restype=ctypes.c_int
b.libflint.arb_get_interval_fmpz_2exp.argtypes=(ctypes.POINTER(b.fmpz_struct),
    ctypes.POINTER(b.fmpz_struct),ctypes.POINTER(b.fmpz_struct),ctypes.POINTER(b.arb_struct))
b.libflint.arb_get_interval_fmpz_2exp.restype=None


def _require_algebraic_native(value):
    """Admit only native domains covered by the total algebraic fallback.

    Calcium's general real/complex domains also admit transcendental values.
    Merely proving that one of those values is real would not establish that
    its selected value can be evaluated by QQbar.  Reject those parents before
    invoking any symbolic real predicate; callers can explicitly perform a
    successful exact QQbar conversion before admission when appropriate.
    """
    if not isinstance(value,(b.qqbar,b.ca,b.fmpz,b.fmpq)):
        raise TypeError('A raw leaf must be a selected QQbar/algebraic-Calcium value or exact integer/rational, never a ball or an unembedded number field')
    if (isinstance(value,b.ca) and not isinstance(value.parent(),
            (b.RealAlgebraicField_ca,b.ComplexAlgebraicField_ca))):
        raise TypeError('A Calcium DAG leaf must belong to a real or complex algebraic Calcium context; general Calcium contexts are not admitted')


def _fraction_in(domain,value):
    value=Fraction(value)
    return (scalar._domain_integer(domain,value.numerator)
            /scalar._domain_integer(domain,value.denominator))


def _rational_expression(value):
    value=Fraction(value)
    numerator={'integer':integer_text(value.numerator)}
    if value.denominator==1:return numerator
    return {'head':{'symbol':'Div'},'arguments':[numerator,{'integer':integer_text(value.denominator)}]}


def _atomic_rational(data):
    if set(data)=={'integer'}:return Fraction(integer_value(data['integer']))
    if (set(data)=={'head','arguments'} and data['head']=={'symbol':'Div'}
            and len(data['arguments'])==2
            and all(set(x)=={'integer'} for x in data['arguments'])):
        return Fraction(integer_value(data['arguments'][0]['integer']),
                        integer_value(data['arguments'][1]['integer']))
    return None


def _frozen(value):
    if isinstance(value,dict):return MappingProxyType({key:_frozen(item) for key,item in value.items()})
    if isinstance(value,(list,tuple)):return tuple(_frozen(item) for item in value)
    return value


def _plain(value):
    if isinstance(value,MappingProxyType):return {key:_plain(item) for key,item in value.items()}
    if isinstance(value,tuple):return [_plain(item) for item in value]
    return value


class RawRealDAG:
    """A raw exact-real scalar; it does not impersonate a native FLINT element."""
    __slots__=('context','index','op','args','_data','_sealed')
    __hash__=None

    def __init__(self,context,index,op,args,data):
        object.__setattr__(self,'context',context)
        object.__setattr__(self,'index',index)
        object.__setattr__(self,'op',op)
        object.__setattr__(self,'args',tuple(args))
        object.__setattr__(self,'_data',_frozen(data))
        object.__setattr__(self,'_sealed',True)

    def __setattr__(self,name,value):
        raise AttributeError('Exact DAG structural nodes are immutable')

    @property
    def data(self):return self._data

    def parent(self):return self.context
    def to_qqbar(self):return self.context.to_qqbar(self)
    def enclose(self,bits=128):return self.context.enclose(self,bits)
    def sign(self):return self.context.sign(self)
    def is_zero(self):return self.sign()==0
    def is_one(self):return (self-1).is_zero()
    def equals(self,other):return (self-self.context(other)).is_zero()
    def is_real(self):return True
    def floor(self):return self.context.floor(self)
    def ceil(self):return -(-self).floor()
    def nearest_integer(self,ties='even'):
        if ties not in ('even','away','toward_zero'):
            raise ValueError('Nearest-integer ties must be even, away or toward_zero')
        lower=self.floor();direction=(self-Fraction(2*lower+1,2)).sign()
        if direction<0:return lower
        if direction>0:return lower+1
        if ties=='even':return lower if lower%2==0 else lower+1
        positive=self.sign()>=0
        return ((lower+1 if positive else lower) if ties=='away'
                else (lower if positive else lower+1))
    def interval(self,bits=53):
        bits=int(bits)
        if bits<0:raise ValueError('Interval bits must be nonnegative')
        scale=1<<bits;lower=(self*scale).floor()
        return Fraction(lower,scale),Fraction(lower+1,scale)
    def rational_enclosure(self,bits=53):return self.context.rational_enclosure(self,bits)
    def as_fraction(self):
        if self.op=='rational':return self.data
        raw=self.to_qqbar()
        if not b.libflint.qqbar_is_rational(raw._ref):
            raise ValueError('The selected DAG value is irrational')
        value=b.QQ(raw)
        return Fraction(integer_value(str(value.numerator())),integer_value(str(value.denominator())))
    def sqrt(self):return self.context.sqrt(self)
    def sqrt_nonnegative(self,*,identity):return self.context.sqrt_nonnegative(self,identity=identity)
    def re(self):return self
    def im(self):return self.context(0)
    def real(self):return self
    def imag(self):return self.context(0)
    def conj(self):return self
    def conjugate(self):return self
    def fexpr(self,**kwargs):return scalar._restore_expression(self.context.expression_data(self))
    def to_data(self):return self.context.to_data(self)
    def __add__(self,other):return self.context.add(self,other)
    def __radd__(self,other):return self.context.add(other,self)
    def __sub__(self,other):return self.context.add(self,-self.context(other))
    def __rsub__(self,other):return self.context.add(other,-self)
    def __mul__(self,other):return self.context.multiply(self,other)
    def __rmul__(self,other):return self.context.multiply(other,self)
    def __truediv__(self,other):return self.context.divide(self,other)
    def __rtruediv__(self,other):return self.context.divide(other,self)
    def __neg__(self):return self.context.multiply(-1,self)
    def __pos__(self):return self
    def __abs__(self):return -self if self.sign()<0 else self
    def __pow__(self,power):
        if isinstance(power,bool) or not isinstance(power,int):
            raise TypeError('A real algebraic DAG only accepts exact integer powers')
        if power<0:return self.context.divide(1,self**(-power))
        result=self.context(1);value=self
        while power:
            if power&1:result=result*value
            power//=2
            if power:value=value*value
        return result
    def __eq__(self,other):
        try:return self.equals(other)
        except (TypeError,ValueError):return NotImplemented
    def __ne__(self,other):
        result=self.__eq__(other)
        return NotImplemented if result is NotImplemented else not result
    def __lt__(self,other):return (self-self.context(other)).sign()<0
    def __le__(self,other):return (self-self.context(other)).sign()<=0
    def __gt__(self,other):return (self-self.context(other)).sign()>0
    def __ge__(self,other):return (self-self.context(other)).sign()>=0
    def __bool__(self):return not self.is_zero()
    def __floor__(self):return self.floor()
    def __ceil__(self):return self.ceil()
    def __int__(self):return self.floor() if self.sign()>=0 else self.ceil()
    def __repr__(self):return f'RawRealDAG(node={self.index}, op={self.op!r})'


class RealDAGContext:
    """Request-scoped exact DAG with lossless import from another context.

    Finite ball probes are acceleration only: if none proves a predicate,
    the complete exact QQbar predicate is used. ``rational_enclosure`` instead
    refines directed balls without a cap until the requested width is proved.
    """
    def __init__(self,*,probe_precisions=(64,128,256),intern_leaf_expressions=True):
        self.probe_precisions=tuple(int(n) for n in probe_precisions)
        if not self.probe_precisions or any(n<2 for n in self.probe_precisions):
            raise ValueError('At least one directed probe of at least two bits is required')
        self.intern_leaf_expressions=bool(intern_leaf_expressions)
        self._nodes=[];self._intern={};self._leaf_ids={};self._leaf_values={};self._imported={}
        self._exact={};self._balls={};self._contexts={};self._signs={};self._floors={}
        self._sqrt_proofs={};self.decisions=[]

    @property
    def nodes(self):return tuple(self._nodes)

    def _node(self,key,op,args=(),data=None):
        if key in self._intern:return self._nodes[self._intern[key]]
        result=RawRealDAG(self,len(self._nodes),op,args,data)
        self._nodes.append(result);self._intern[key]=result.index
        return result

    def __call__(self,value=0):
        if isinstance(value,RawRealDAG):
            return value if value.context is self else self.import_node(value)
        if isinstance(value,bool):raise TypeError('Boolean is not a real algebraic DAG input')
        if isinstance(value,(int,Fraction)):
            value=Fraction(value)
            return self._node(('rational',value),'rational',data=value)
        if isinstance(value,scalar.Real):
            return self.from_raw_real(value._v,real_identity='Existing exact Real scalar type')
        if isinstance(value,(b.qqbar,b.ca,b.fmpz,b.fmpq)):
            _require_algebraic_native(value)
            if isinstance(value,(b.fmpz,b.fmpq)):
                value=b.QQbar(value)
            if not scalar._is_real(value):raise ValueError('A real DAG leaf must be exactly real')
            return self.from_raw_real(value,real_identity='Exact native real predicate checked')
        raise TypeError('DAG inputs must be exact real scalars, integers or Fractions')

    def from_raw_real(self,value,*,real_identity):
        if isinstance(value,RawRealDAG):return self(value)
        if not isinstance(real_identity,str) or not real_identity.strip():
            raise ValueError('A raw leaf needs a named exact real premise')
        _require_algebraic_native(value)
        identity=id(value)
        if identity in self._leaf_ids:
            retained,index=self._leaf_ids[identity]
            if retained is not value:raise ArithmeticError('Exact leaf identity cache ownership failed')
            return self._nodes[index]
        expression=scalar._expression_data(value.fexpr(serialize=True))
        rational=_atomic_rational(expression)
        if rational is not None:
            result=self(rational);self._leaf_ids[identity]=(value,result.index);return result
        if self.intern_leaf_expressions:
            import json
            # Full exact encoding is the key; Python hash collisions still
            # require complete string equality, never a digest-only premise.
            key=('leaf_expression',json.dumps(expression,sort_keys=True,separators=(',',':')))
        else:key=('leaf_object',identity)
        result=self._node(key,'leaf',data={'expression':expression,
                                        'real_identity':real_identity})
        if result.index not in self._leaf_values:
            # Own a native exact copy. Caller-side rebinding or explicitly
            # mutating the original native element cannot alter this leaf.
            self._leaf_values[result.index]=value.parent()(value)
        # Keep every cache-key object alive, including rational or duplicate
        # expression inputs that did not create a new node.
        self._leaf_ids[identity]=(value,result.index)
        return result

    def _sum_terms(self,constant,terms):
        merged={};pending=list(terms)
        while pending:
            factor,node=pending.pop()
            if not factor:continue
            if node.op=='rational':constant+=factor*node.data
            elif node.op=='sum':
                c,weights=node.data;constant+=factor*c
                pending.extend((factor*w,self._nodes[i]) for i,w in zip(node.args,weights))
            else:
                if node.op=='product':
                    factor*=node.data
                    node=self._product_nodes(Fraction(1),[self._nodes[i] for i in node.args])
                    if node.op in ('sum','rational'):
                        pending.append((factor,node));continue
                merged[node.index]=merged.get(node.index,Fraction(0))+factor
        pairs=tuple((i,c) for i,c in sorted(merged.items()) if c)
        if not pairs:return self(constant)
        if not constant and len(pairs)==1:
            return self._product_nodes(pairs[0][1],[self._nodes[pairs[0][0]]])
        return self._node(('sum',constant,pairs),'sum',tuple(i for i,c in pairs),
                          (constant,tuple(c for i,c in pairs)))

    def add(self,left,right):
        return self._sum_terms(Fraction(0),[(Fraction(1),self(left)),(Fraction(1),self(right))])

    def _product_nodes(self,constant,values):
        counts=Counter();pending=list(values)
        while pending:
            node=pending.pop()
            if node.op=='rational':constant*=node.data
            elif node.op=='product':
                constant*=node.data;pending.extend(self._nodes[i] for i in node.args)
            else:counts[node.index]+=1
        if not constant:return self(0)
        # The selected principal nonnegative root always squares to its
        # original radicand, even if related roots are algebraically dependent.
        changed=True
        while changed:
            changed=False
            for i,count in list(counts.items()):
                node=self._nodes[i]
                if node.op=='sqrt' and count>=2:
                    counts[i]%=2
                    child=self._nodes[node.args[0]]
                    if child.op=='rational':constant*=child.data**(count//2)
                    else:counts[child.index]+=count//2
                    changed=True
            for i,count in list(counts.items()):
                node=self._nodes[i]
                if node.op=='inverse' and count and counts[node.args[0]]:
                    cancel=min(count,counts[node.args[0]])
                    counts[i]-=cancel;counts[node.args[0]]-=cancel
                    changed=True
        if not constant:return self(0)
        args=tuple(i for i,n in sorted(counts.items()) for _ in range(n))
        if not args:return self(constant)
        if constant==1 and len(args)==1:return self._nodes[args[0]]
        return self._node(('product',constant,args),'product',args,constant)

    def multiply(self,left,right):return self._product_nodes(Fraction(1),[self(left),self(right)])

    def _inverse_nonzero(self,value):
        if value.op=='rational':return self(1/value.data)
        if value.op=='inverse':return self._nodes[value.args[0]]
        result=self._node(('inverse',value.index),'inverse',(value.index,),
                          {'nonzero_guard':'complete exact predicate at original node construction'})
        if value.index in self._signs:self._signs[result.index]=self._signs[value.index]
        return result

    def divide(self,left,right):
        left,right=self(left),self(right)
        if right.is_zero():raise ZeroDivisionError('An exact DAG denominator is zero')
        return self.multiply(left,self._inverse_nonzero(right))

    def sqrt(self,value):
        value=self(value);sign=value.sign()
        if sign<0:raise ValueError('The real DAG only constructs selected nonnegative square roots')
        result=self.sqrt_nonnegative(value,identity='Complete exact radicand sign checked')
        self._signs[result.index]=sign
        return result

    def sqrt_nonnegative(self,value,*,identity):
        value=self(value)
        if not isinstance(identity,str) or not identity.strip():
            raise ValueError('A selected nonnegative square root needs a named source premise')
        if value.op=='rational':
            if value.data<0:raise ValueError('The claimed nonnegative rational radicand is negative')
            a,c=isqrt(value.data.numerator),isqrt(value.data.denominator)
            if a*a==value.data.numerator and c*c==value.data.denominator:return self(Fraction(a,c))
        result=self._node(('sqrt',value.index),'sqrt',(value.index,))
        self._sqrt_proofs.setdefault(result.index,[]).append(identity)
        if self._signs.get(value.index) in (0,1):self._signs[result.index]=self._signs[value.index]
        return result

    def _reachable(self,value):
        value=self(value);seen=set();todo=[value.index]
        while todo:
            i=todo.pop()
            if i in seen:continue
            seen.add(i);todo.extend(self._nodes[i].args)
        return sorted(seen)

    def import_node(self,value):
        if value.context is self:return value
        key=(value.context,value.index)
        if key in self._imported:return self._nodes[self._imported[key]]
        origin=value.context
        for i in origin._reachable(value):
            old=origin._nodes[i];old_key=(origin,i)
            if old_key in self._imported:continue
            args=[self._nodes[self._imported[origin,j]] for j in old.args]
            if old.op=='rational':new=self(old.data)
            elif old.op=='leaf':new=self.from_raw_real(origin._leaf_values[i],real_identity=old.data['real_identity'])
            elif old.op=='sum':new=self._sum_terms(old.data[0],list(zip(old.data[1],args)))
            elif old.op=='product':new=self._product_nodes(old.data,args)
            elif old.op=='inverse':new=self._inverse_nonzero(args[0])
            elif old.op=='sqrt':new=self.sqrt_nonnegative(args[0],identity='Losslessly imported original selected nonnegative-root premise')
            else:raise ValueError('Unknown exact DAG operation')
            self._imported[old_key]=new.index
            if i in origin._signs:self._signs[new.index]=origin._signs[i]
        return self._nodes[self._imported[key]]

    def _ball_contexts(self,bits):
        bits=int(bits)
        if bits<2:raise ValueError('At least two enclosure bits are required')
        if bits not in self._contexts:
            complex_context=b.ComplexField_acb(prec=bits);real_context=b.RealField_arb(prec=bits)
            if (b.libgr.gr_ctx_sizeof_elem(complex_context._ref)!=ctypes.sizeof(b.acb_struct)
                    or b.libgr.gr_ctx_sizeof_elem(real_context._ref)!=ctypes.sizeof(b.arb_struct)):
                raise ImportError('Pinned Arb/Acb context size does not match the official wrapper')
            self._contexts[bits]=(complex_context,real_context)
        return self._contexts[bits]

    def enclose(self,value,bits=128):
        value=self(value);bits=int(bits);context,_=self._ball_contexts(bits)
        for i in self._reachable(value):
            key=(i,bits)
            if key in self._balls:continue
            node=self._nodes[i];args=[self._balls[j,bits] for j in node.args]
            if node.op=='rational':result=_fraction_in(context,node.data)
            elif node.op=='leaf':result=context(self._leaf_values[i]).re()
            elif node.op=='sum':
                constant,weights=node.data;result=_fraction_in(context,constant)
                for weight,arg in zip(weights,args):result+=_fraction_in(context,weight)*arg
            elif node.op=='product':
                result=_fraction_in(context,node.data)
                for arg in args:result*=arg
            elif node.op=='inverse':result=context(1)/args[0]
            elif node.op=='sqrt':result=args[0].sqrt().re()
            else:raise ValueError('Unknown exact DAG operation')
            self._balls[key]=result
        return self._balls[value.index,bits]

    def _bounds(self,value,bits):
        _,real_context=self._ball_contexts(bits)
        ball=real_context(self.enclose(value,bits).re())
        if not b.libflint.arb_is_finite(ball._ref):return None
        low,high,exponent=b.ZZ(),b.ZZ(),b.ZZ()
        b.libflint.arb_get_interval_fmpz_2exp(low._ref,high._ref,exponent._ref,ball._ref)
        low,high,exponent=(integer_value(str(v)) for v in (low,high,exponent))
        if exponent>=0:return Fraction(low<<exponent),Fraction(high<<exponent)
        return Fraction(low,1<<(-exponent)),Fraction(high,1<<(-exponent))

    def to_qqbar(self,value):
        value=self(value)
        for i in self._reachable(value):
            if i in self._exact:continue
            node=self._nodes[i];args=[self._exact[j] for j in node.args]
            if node.op=='rational':result=_fraction_in(b.QQbar,node.data)
            elif node.op=='leaf':
                result=scalar._qq(self._leaf_values[i])
                if not b.libflint.qqbar_is_real(result._ref):
                    raise ArithmeticError('An imported exact-real leaf premise is false')
            elif node.op=='sum':
                constant,weights=node.data;result=_fraction_in(b.QQbar,constant)
                for weight,arg in zip(weights,args):result+=_fraction_in(b.QQbar,weight)*arg
            elif node.op=='product':
                result=_fraction_in(b.QQbar,node.data)
                for arg in args:result*=arg
            elif node.op=='inverse':
                if args[0].is_zero():raise ArithmeticError('An imported exact nonzero denominator premise is false')
                result=1/args[0]
            elif node.op=='sqrt':
                if args[0]<0:raise ArithmeticError('An imported selected nonnegative-root premise is false')
                result=args[0].sqrt()
            else:raise ValueError('Unknown exact DAG operation')
            self._exact[i]=result
        return self._exact[value.index]

    def sign(self,value):
        value=self(value)
        if value.index in self._signs:return self._signs[value.index]
        if value.op=='rational':result=(value.data>0)-(value.data<0);method='exact_rational'
        else:
            result=None;used=[]
            for bits in self.probe_precisions:
                used.append(bits)
                try:bounds=self._bounds(value,bits)
                except scalar._UNDECIDED:bounds=None
                if bounds is None:continue
                low,high=bounds
                if low>0:result=1
                elif high<0:result=-1
                elif low==high==0:result=0
                if result is not None:method='directed_ball_separation_or_exact_zero';break
            if result is None:
                exact=value.to_qqbar();result=0 if exact.is_zero() else (1 if exact>0 else -1)
                method='complete_exact_QQbar_fallback'
            self.decisions.append(dict(operation='sign',node=value.index,method=method,
                probe_precisions=used,result=result,approximate_decision=False))
        self._signs[value.index]=result;return result

    def floor(self,value):
        value=self(value)
        if value.index in self._floors:return self._floors[value.index]
        if value.op=='rational':result=value.data.numerator//value.data.denominator;method='exact_rational'
        else:
            result=None;used=[];bounds=None
            for bits in self.probe_precisions:
                used.append(bits)
                try:bounds=self._bounds(value,bits)
                except scalar._UNDECIDED:bounds=None
                if bounds is None:continue
                low,high=bounds;a=low.numerator//low.denominator;c=high.numerator//high.denominator
                if a==c:result=a;method='exact_floor_cell_from_directed_endpoints';break
            # A p-bit scaling can require more than the fixed inexpensive
            # probes. Refine while the enclosure has width at least one (or
            # an intermediate denominator is not yet separated). This is an
            # unbounded enclosure refinement, not a tolerance decision.
            precision=used[-1]
            while result is None and (bounds is None or bounds[1]-bounds[0]>=1):
                precision*=2;used.append(precision)
                try:bounds=self._bounds(value,precision)
                except scalar._UNDECIDED:bounds=None
                if bounds is None:continue
                low,high=bounds;a=low.numerator//low.denominator;c=high.numerator//high.denominator
                if a==c:result=a;method='exact_floor_cell_from_directed_endpoints';break
            if result is None:
                result=integer_value(str(b.ZZ(value.to_qqbar().floor())))
                method='complete_exact_QQbar_fallback'
            self.decisions.append(dict(operation='floor',node=value.index,method=method,
                probe_precisions=used,result=integer_text(result),approximate_decision=False))
        self._floors[value.index]=result;return result

    def rational_enclosure(self,value,bits=53):
        value=self(value);bits=int(bits)
        if bits<0:raise ValueError('Requested enclosure bits must be nonnegative')
        precision=max(16,bits+16)
        while True:
            try:bounds=self._bounds(value,precision)
            except scalar._UNDECIDED:bounds=None
            if bounds is not None and bounds[1]-bounds[0]<=Fraction(1,1<<bits):return bounds
            precision*=2

    def expression_data(self,value):
        value=self(value);indices=self._reachable(value)
        def symbol(index):return {'symbol':'exact_dag_'+str(index)}
        def call(name,*args):return {'head':{'symbol':name},'arguments':list(args)}
        definitions=[]
        for i in indices:
            node=self._nodes[i];args=[symbol(j) for j in node.args]
            if node.op=='rational':expression=_rational_expression(node.data)
            elif node.op=='leaf':expression=_plain(node.data['expression'])
            elif node.op=='sum':
                constant,weights=node.data
                expression=call('Add',_rational_expression(constant),
                    *(call('Mul',_rational_expression(c),arg) for c,arg in zip(weights,args)))
            elif node.op=='product':expression=call('Mul',_rational_expression(node.data),*args)
            elif node.op=='inverse':expression=call('Div',{'integer':'1'},args[0])
            elif node.op=='sqrt':expression=call('Sqrt',args[0])
            else:raise ValueError('Unknown exact DAG operation')
            definitions.append(call('Def',symbol(i),expression))
        # FLINT's selected-expression reader binds Where definitions from
        # right to left; dependencies must therefore appear to their right.
        return call('Where',symbol(value.index),*reversed(definitions))

    def to_data(self,value):
        value=self(value);records=[]
        for i in self._reachable(value):
            node=self._nodes[i];row={'id':i,'op':node.op,'args':list(node.args)}
            if node.op=='rational':row['rational']=fraction_text(node.data)
            elif node.op=='leaf':row.update(expression=_plain(node.data['expression']),real_identity=node.data['real_identity'])
            elif node.op=='sum':row.update(constant=fraction_text(node.data[0]),weights=[fraction_text(c) for c in node.data[1]])
            elif node.op=='product':row['coefficient']=fraction_text(node.data)
            elif node.op=='sqrt':row['nonnegative_premises']=list(self._sqrt_proofs.get(i,[]))
            records.append(row)
        return {'schema':'selected-exact-real-DAG-v1','root':value.index,'nodes':records,
                'approximate_values_used':False}

    @classmethod
    def from_data(cls,data,*,context=None,verify_premises=True):
        if not isinstance(data,dict) or data.get('schema')!='selected-exact-real-DAG-v1':
            raise ValueError('Unknown exact DAG schema')
        if type(verify_premises) is not bool:raise TypeError('The premise verification flag must be boolean')
        if not isinstance(data.get('nodes'),list):raise ValueError('Saved exact DAG nodes must be a list')
        root=data.get('root')
        if isinstance(root,bool) or not isinstance(root,int) or root<0:raise ValueError('Invalid exact DAG root id')
        context=cls() if context is None else context
        if not isinstance(context,cls):raise TypeError('An exact real DAG context is required')
        values={};last_index=-1
        def rational(row,key):
            if not isinstance(row.get(key),str):raise ValueError('Saved rational coordinates require exact text')
            return fraction_value(row[key])
        for row in data['nodes']:
            if not isinstance(row,dict) or not isinstance(row.get('args'),list):
                raise ValueError('A saved exact DAG node needs a list of exact argument ids')
            index=row['id']
            if isinstance(index,bool) or not isinstance(index,int) or index<=last_index:
                raise ValueError('Invalid or duplicate exact DAG node id')
            if any(isinstance(i,bool) or not isinstance(i,int) or i not in values for i in row['args']):
                raise ValueError('Exact DAG nodes must be topologically ordered')
            args=[values[i] for i in row['args']];op=row['op']
            if op in ('rational','leaf') and args:raise ValueError('An exact leaf cannot have arguments')
            if op=='rational':value=context(rational(row,'rational'))
            elif op=='leaf':
                if not isinstance(row.get('real_identity'),str) or not row['real_identity'].strip():
                    raise ValueError('A saved real leaf needs its declared real identity')
                expression=scalar._restore_expression(row['expression'])
                if scalar._CA is None:raw=b.QQbar(expression)
                else:
                    try:raw=scalar._CA(expression)
                    except (ValueError,*scalar._UNDECIDED):raw=b.QQbar(expression)
                if verify_premises and not scalar._is_real(raw):raise ValueError('Saved exact-real leaf is not real')
                value=context.from_raw_real(raw,real_identity='Saved selected-real expression checked' if verify_premises else row['real_identity'])
            elif op=='sum':
                weights=row.get('weights')
                if (not isinstance(weights,list) or len(weights)!=len(args)
                        or not args or any(not isinstance(c,str) for c in weights)):
                    raise ValueError('Every exact sum argument needs precisely one rational weight')
                value=context._sum_terms(rational(row,'constant'),list(zip([fraction_value(c) for c in weights],args)))
            elif op=='product':
                if not args:raise ValueError('An exact product node needs at least one argument')
                value=context._product_nodes(rational(row,'coefficient'),args)
            elif op=='inverse':
                if len(args)!=1:raise ValueError('Invalid inverse arity')
                value=context.divide(1,args[0]) if verify_premises else context._inverse_nonzero(args[0])
            elif op=='sqrt':
                if len(args)!=1:raise ValueError('Invalid square-root arity')
                premises=row.get('nonnegative_premises')
                if (not isinstance(premises,list) or not premises
                        or any(not isinstance(p,str) or not p.strip() for p in premises)):
                    raise ValueError('A saved selected square root needs its original nonnegative premise')
                value=context.sqrt(args[0]) if verify_premises else context.sqrt_nonnegative(args[0],identity='Saved original selected nonnegative root premise')
            else:raise ValueError('Unknown exact DAG operation')
            values[index]=value;last_index=index
        if root not in values:raise ValueError('Missing exact DAG output node')
        return values[root]


def defer_real(value,context=None):
    """Wrap an exact selected real value at a deliberate late boundary."""
    return (RealDAGContext() if context is None else context)(value)


def from_data(data,*,context=None,verify_premises=True):
    return RealDAGContext.from_data(data,context=context,verify_premises=verify_premises)


# Register only completed class definitions. exact_scalar deliberately loads
# this optional representation lazily, so either module may be imported first.
scalar._RawRealDAG=RawRealDAG
scalar._RealDAGContext=RealDAGContext
scalar._DEFERRED_TYPES=(RawRealDAG,)
