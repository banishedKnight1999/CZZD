"""Exact source outer symmetric product before exported radical expansion.

The selected source circles and matrix order are unchanged. Operations run in
a dependency-closed local tower, and the resulting S entries are exported as
exact selected algebraic values before Cayley products are constructed.
"""
from .exact_scalar import Complex
from .exact_matrix import Matrix


class PairMatrices:
    def __init__(self,tower):
        self.t=tower;self.z=tower(0);self.o=tower(1)
        self.zero=(self.z,self.z);self.one=(self.o,self.z);self.i=(self.z,self.o)
    def add(self,a,b):return (a[0]+b[0],a[1]+b[1])
    def neg(self,a):return (-a[0],-a[1])
    def conj(self,a):return (a[0],-a[1])
    def mul(self,a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def eye(self,n):return [[self.one if i==j else self.zero for j in range(n)] for i in range(n)]
    def scale(self,a,x):return [[self.mul(x,v) for v in row] for row in a]
    def sum(self,*matrices):
        out=[[self.zero for _ in row] for row in matrices[0]]
        for a in matrices:
            out=[[self.add(x,y) for x,y in zip(rowa,rowb)] for rowa,rowb in zip(out,a)]
        return out
    def product(self,a,b):
        out=[]
        for i in range(len(a)):
            row=[]
            for j in range(len(b[0])):
                value=self.zero
                for k in range(len(b)):value=self.add(value,self.mul(a[i][k],b[k][j]))
                row.append(value)
            out.append(row)
        return out
    def dagger(self,a):return [[self.conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]
    def kron(self,a,b):return [[self.mul(a[i//len(b)][j//len(b[0])],b[i%len(b)][j%len(b[0])])
        for j in range(len(a[0])*len(b[0]))] for i in range(len(a)*len(b))]
    def axis(self,a):
        return [[(a[2],self.z),(a[0],-a[1])],[(a[0],a[1]),(-a[2],self.z)]]
    def involution(self,a,p,square,conjugate=True):
        c,s=square;pa=self.product(p,a);ap=self.product(a,p);pap=self.product(pa,p)
        aterm=self.scale(a,((1+c)/2,self.z))
        pterm=self.scale(pap,((1-c)/2 if conjugate else (c-1)/2,self.z))
        cross=self.sum(pa,self.scale(ap,(-self.o,self.z) if conjugate else self.one))
        return self.sum(aterm,pterm,self.scale(cross,(self.z,s/2)))
    def spinflip(self,a):
        signs=(-1,1,1,-1)
        return [[self.mul((self.t(signs[i]*signs[j]),self.z),a[3-j][3-i])
                 for j in range(4)] for i in range(4)]
    def magic(self,a):
        z,o,i=self.zero,self.one,self.i
        b=[[o,i,z,z],[z,z,i,o],[z,z,i,self.neg(o)],[o,self.neg(i),z,z]]
        return self.scale(self.product(self.product(self.dagger(b),a),b),(self.o/2,self.z))


def _native_outer_symmetric_product(state,*,progress=None,verify_identities=True):
    t=state['tower'];math=PairMatrices(t);data=state['source_native_axes']
    def event(name,**details):
        if progress:progress(name,details)
    P,Q=data['raw_P'],data['raw_Q'];zero=t(0);one=t(1)
    B=sum((x*x for x in Q[1:]),zero)
    if B.is_zero():raise ValueError('The source-native prototype requires noncentral Q')
    bn=t.sqrt(B,name='source_outer_Q_vector_positive_norm')
    p=[x/data['P_norm'] for x in P];q=[x/bn for x in Q[1:]];m=data['m']
    zu2=state['zu_squared']
    zv2=(Q[0]/data['Q_norm'],-bn/data['Q_norm'])
    zd2=(data['pair_cosine'],data['pair_sine_over_raw_q_norm']*bn)
    qconj=state['conjugator_native_quaternion']
    auxiliary=state.get('auxiliary')
    if auxiliary is None:
        v=t.base.values
        auxiliary={'D':[[tuple(t(v['aux_D',i,j,k]) for k in range(2))
                          for j in range(4)] for i in range(4)],
                   'zV':tuple(t(v['aux_zV',k]) for k in range(2))}
    if verify_identities:
        if any(sum((x*x for x in v),zero)!=one for v in (p,q,m,qconj)):
            raise ArithmeticError('A source-native outer direction or quaternion lost its unit norm')
        if any(c*c+s*s!=one for c,s in (zu2,zv2,zd2,auxiliary['zV'])):
            raise ArithmeticError('A source-native outer circle lost its unit norm')
    event('outer_native_source_inputs_ready')
    i2=math.eye(2);aa,bb,mm=map(math.axis,(p,q,m))
    middle=math.sum(math.scale(math.eye(4),(qconj[0],zero)),
                    math.scale(math.kron(math.axis(qconj[1:]),mm),math.i))
    event('outer_native_middle_completed')
    out=math.involution(middle,math.kron(aa,bb),zd2,False)
    event('outer_native_pair_sandwich_completed')
    out=math.involution(out,math.kron(aa,i2),zu2)
    event('outer_native_first_local_conjugation_completed')
    out=math.involution(out,math.kron(i2,bb),zv2)
    event('outer_native_second_local_conjugation_completed')
    dh=math.dagger(auxiliary['D'])
    out=math.product(math.product(math.spinflip(dh),out),dh)
    event('outer_native_original_D_factors_completed')
    zz=math.kron(math.axis([zero,zero,one]),math.axis([zero,zero,one]))
    out=math.involution(out,zz,math.mul(auxiliary['zV'],auxiliary['zV']),False)
    event('outer_native_V_sandwich_completed')
    out=math.magic(out)
    event('outer_native_magic_transform_completed')
    if verify_identities and any(out[i][j]!=out[j][i] for i in range(4) for j in range(4)):
        raise ArithmeticError('The source symmetric product lost exact transpose symmetry')
    proof={'method':'source_outer_spin_product_in_retained_selected_tower',
        'same_doubled_involution_matrix_order':True,
        'source_axes_circles_quaternion_and_transpose_symmetry_checked':bool(verify_identities),
        'original_D_and_V_preserved':True,'half_circle_roots_not_needed':True,
        'normalized_angle_or_matrix_coordinate_reimport_used':False,
        'approximate_decisions_or_changed_source_values_used':False,'tower':t.evidence}
    return out,proof


def _export_matrix(tower,entries,*,canonical=False,progress=None):
    from .exact_scalar import Real
    result=[]
    for i,row in enumerate(entries):
        current=[]
        for j,pair in enumerate(row):
            coordinates=[]
            for k,value in enumerate(pair):
                if progress:progress('outer_native_coordinate_export_started',{'row':i,'column':j,'component':k,'canonical':canonical})
                coordinates.append(Real._from_raw(tower.raw(value),checked=True) if canonical else tower.export(value))
                if progress:progress('outer_native_coordinate_export_completed',{'row':i,'column':j,'component':k,'canonical':canonical})
            current.append(Complex(*coordinates))
        result.append(current)
    return Matrix(result)


def source_outer_symmetric_product(state,*,with_evidence=False,export_outputs=True,
                                   verify_identities=True,progress=None):
    """The same source ``Uc.T*Uc``, reduced before any Cayley expansion.

    The existing noncentral source branch supplies this state. A local copy of
    precisely the required positive-root dependencies prevents unrelated
    quaternion-tail roots from increasing intermediate coefficient masks.
    The original selected values, signs and parent state are unchanged.
    """
    from .exact_tower_subcontext import restrict_tower
    t=state['tower'];auxiliary=state.get('auxiliary')
    if auxiliary is None:
        values=t.base.values
        auxiliary={'D':[[tuple(t(values['aux_D',i,j,k]) for k in range(2))
                          for j in range(4)] for i in range(4)],
                   'zV':tuple(t(values['aux_zV',k]) for k in range(2))}
    inputs={key:state[key] for key in ('source_native_axes','zu_squared','conjugator_native_quaternion')}
    inputs['auxiliary']=auxiliary
    local_tower,local,restriction=restrict_tower(t,inputs,progress=progress)
    local['tower']=local_tower
    entries,proof=_native_outer_symmetric_product(local,progress=progress,
                                                 verify_identities=verify_identities)
    proof=dict(proof,operation_local_root_dependencies=restriction,
        canonical_export_before_Cayley_products=True,
        exact_selected_values_rounded=False)
    packet={'tower':local_tower,'entries':entries,'proof':proof}
    state['outer_symmetric_native_packet']=packet
    result=(export_outer_symmetric_product(state,progress=progress)
            if export_outputs else entries)
    return (result,proof) if with_evidence else result


def export_outer_symmetric_product(state,*,progress=None):
    """Export this already evaluated source S with exact selected values."""
    packet=state['outer_symmetric_native_packet']
    if 'matrix' not in packet:
        packet['matrix']=_export_matrix(packet['tower'],packet['entries'],
                                       canonical=True,progress=progress)
    return packet['matrix']
