"""Directed enclosure evaluation of v17 exact_algebra.signed_kak, §14.4.

Scope: the source has already established the SU(4) premise, the Cayley
spectrum must be simple and all branch comparisons must be certified.
Overlapping enclosures do not establish zero, a tie or a root choice.
"""
from itertools import permutations
from balls import *

_PAIRS=((0,2),(1,2),(0,1))

def _real(z,reason):
    if not z.imag.lo<=0<=z.imag.hi:
        raise ArithmeticError('Contradiction to '+reason)
    return z.real

def _unit_sign(z,reason):
    r=_real(z,reason)
    sign=r.sign()
    lo,hi=r.bounds()
    if not sign or not lo<=sign<=hi:
        raise ArithmeticError('Expected a proved ±1 from '+reason)
    return sign

def _real_matrix(a,reason):
    return mat([[_real(v,reason) for v in row] for row in a])

def _first_largest(x,reason):
    """Only compare a proposed winner to each rival. Ties favor the first."""
    k=max(range(len(x)),key=lambda j:x[j].lo)
    for j,v in enumerate(x):
        if j!=k and (x[k].lo<v.hi or (x[k].lo==v.hi and j<k)):
            raise Unresolved('KAK first maximum unresolved: '+reason)
    return k

def _orientation(a):
    # Leibniz evaluation avoids pivot choices when a minor may vanish.
    v=c(0)
    for p in permutations(range(4)):
        s=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        v+=a[0,p[0]]*a[1,p[1]]*a[2,p[2]]*a[3,p[3]]*s
    return _unit_sign(v,'orthogonal determinant')

def _magic(a,inverse=False):
    N=mat([[1,I,0,0],[0,0,I,1],[0,0,I,-1],[1,-I,0,0]])
    return (N@a@dag(N) if inverse else dag(N)@a@N)/2

def _pole(s,known_real_spin_trace):
    """§14.4 pole order, exact_pole.py scalar adjugate and norm formulas."""
    a=tr(s)
    if known_real_spin_trace:
        a=c(_real(a,'RIGHT real spin trace'))
    b=_real(sum((s[i,i]*s[j,j]-s[i,j]*s[j,i] for i in range(4)
                 for j in range(i+1,4)),c(0)),'SU(4) real second coefficient')
    trial=[]
    s2=s@s
    for j,z in enumerate((c(1),c(7,24)/25,c(-20,15)/25,c(-20,-15)/25,c(7,-24)/25)):
        zz=z*z;rotated=z.conjugate()*a
        d=2*zz.real+2*rotated.real+b
        dp=-4*zz.imag+2*rotated.imag
        dpp=-8*zz.real-2*rotated.real
        margin=25*d*d-(dp*dp-d*dpp)
        # A strictly negative margin rejects even a possibly singular pole.
        # Exact singularity also rejects independently of the margin.
        if margin.hi<0 or d.lo==d.hi==0:
            trial.append(False);continue
        if d.lo<=0<=d.hi or margin.lo<0:
            raise Unresolved('KAK pole '+str(j)+' not separated')
        trial.append(True)
        adj=(eye(4)*(1+a*z+b*zz)-s*(z*(1+a*z))+s2*zz+dag(s)*(zz*z))
        inverse=adj*(zz.conjugate()/d)
        ac=(inverse*2-eye(4))*I/16
        even=None
        if j==0 and known_real_spin_trace:
            # exact_pole.special_unitary_cayley_polynomial: the two odd
            # coefficients vanish identically for real trace and pole 1.
            even=((2-2*a.real+b)/(16**4*d),(-12+2*b)/(16**2*d))
        return j,z,_real_matrix(ac,'Cayley matrix is real symmetric'),trial,even
    raise ArithmeticError('No prescribed safe Cayley pole')

def _even_spectrum(ac,coeff):
    """Real-spin pole 1 has the source even quartic t^4+b*t^2+d."""
    d,b=coeff
    upper=(-b+sqrt(b**2-4*d))/2
    lower=d/upper
    if not (lower>0 and lower<upper):
        raise Unresolved('KAK requires a simple even spectrum')
    x,y=sqrt(lower),sqrt(upper)
    values=vec([-y,-x,x,y])
    columns=[]
    for t in values:
        # A simple-root adjugate is a nonzero real multiple of vv^T.
        # Any proved nonzero column therefore gives the same source line.
        T=ac-eye(4)*t
        def cofactor(i,j):
            return ((-1)**(i+j))*det(np.delete(np.delete(T,i,axis=0),j,axis=1))
        diagonal=[abs(cofactor(i,i)) for i in range(4)]
        k=max(range(4),key=lambda i:diagonal[i].lo)
        if diagonal[k].lo<=0:raise Unresolved('KAK even eigenspace pivot')
        columns.append(unit(np.asarray([cofactor(k,j) for j in range(4)],dtype=object)))
    return values,np.stack(columns,axis=1)

def _lift(o,side):
    """Original signed lift of an SO(4) factor, using the first longest row."""
    a=_magic(o,inverse=True)
    basis=(I2,)+(tuple(p*I for p in P))
    C=np.array([[_real(tr(dag(kron(x,y))@a)/4,'real SO(4) lift coefficients')
                 for y in basis] for x in basis],dtype=object)
    lengths=[dot(row,row) for row in C]
    k=_first_largest(lengths,side+' local lift')
    if lengths[k].lo<=0:raise Unresolved('KAK positive row norm')
    b=C[k,:]/sqrt(lengths[k])
    return qmat(C@b),qmat(b),k

def _half(z):
    """Source principal circle root, including -1 -> i, stable on either chart."""
    if z.real.hi<0:
        if z.imag.lo==z.imag.hi==0:return I
        sign=z.imag.sign()
        y=sqrt((1-z.real)/2)*sign
        return c(z.imag/(2*y),y)
    return circle_sqrt(z)

def _real_spin_pair(lam):
    """Recover the unique fourth-root direction from the real-spin premise.

    S has self-inversive SU(4) characteristic polynomial. Real spin trace
    makes all coefficients real. Its four simple unit roots therefore form
    conjugate pairs: real roots could only be +1 and -1, whose product -1
    contradicts det(S)=1. Exactly one pair among indices 0,1,2 is conjugate.
    Exclude the other pairs with outward bounds on their imaginary and real
    parts. No near equality is accepted. The principal roots of the conjugate
    nonreal pair have product +1. No other pair has product ±1.
    """
    remaining=[]
    for k,(i,j) in enumerate(_PAIRS):
        r=lam[i]-lam[j].conjugate()
        if r.real.lo<=0<=r.real.hi and r.imag.lo<=0<=r.imag.hi:remaining.append(k)
    if not remaining:raise ArithmeticError('Real-spin conjugation premise contradicted')
    if len(remaining)!=1:raise Unresolved('KAK conjugate pair ambiguous')
    return remaining[0]

def signed_kak(h,known_real_spin_trace=False):
    """Input is an enclosure of the exact signed SU(4) source input."""
    if h.shape!=(4,4):raise ValueError('Expected 4x4 signed KAK input')
    uc=_magic(h);s=uc.T@uc
    index,pole,ac,trials,even=_pole(s,known_real_spin_trace)
    values,columns=eig_herm(ac) if even is None else _even_spectrum(ac,even)
    if any(values[k].hi>=values[k+1].lo for k in range(3)):
        raise Unresolved('KAK requires simple ordered spectrum')
    # The real symmetric eigenvectors have a real representative. Both a
    # direct real adjugate and the eig_herm phase rule select such a vector.
    # For simple roots this equals the source RREF kernel up to a sign,
    # removed by the source first-largest-coordinate-positive convention.
    o=_real_matrix(columns,'real symmetric representative')
    pivots=[]
    for j in range(4):
        row=_first_largest([z.real*z.real for z in o[:,j]],'eigenvector '+str(j))
        pivots.append(row)
        sign=o[row,j].real.sign()
        if not sign:raise ArithmeticError('Zero principal coordinate')
        if sign<0:o[:,j]=-o[:,j]
    orientation=_orientation(o)
    if orientation<0:o[:,3]=-o[:,3]
    lam=[pole.conjugate()*(1+I*16*t)/(1-I*16*t) for t in values]
    missing=_real_spin_pair(lam) if known_real_spin_trace else None
    w=[_half(z) for z in lam]
    sign=_unit_sign(w[0]*w[1]*w[2]*w[3],'principal product squared is det(S)')
    if sign<0:w[3]=-w[3]
    ol=_real_matrix((uc@o)@diag([z.conjugate() for z in w]),'linked real left factor')
    L1,L2,lk=_lift(ol,'left');R1,R2,rk=_lift(o.T,'right')
    z=[c(1) if k==missing else _half(w[i]*w[j]) for k,(i,j) in enumerate(_PAIRS)]
    ratio=_unit_sign(z[0]*z[1].conjugate()*z[2]*w[0].conjugate(),'Cartan linked sign')
    if ratio<0:z[0]=-z[0]
    kroot=None if missing is None else (2 if missing==0 and ratio<0 else 0)
    witness={'source_section':'14.4','pole_index':index,'accepted_poles':trials,
             'source_even_quartic_radical_evaluation':even is not None,
             'eigenvector_pivots':pivots,'orientation':orientation,
             'eigenspace_multiplicities':[1]*4,
             'last_spectral_root_flipped':sign<0,'cartan_first_circle_flipped':ratio<0,
             'left_lift_pivot':lk,'right_lift_pivot':rk,
             'real_spin_trace_premise_supplied':bool(known_real_spin_trace),
             'missing':missing,'kroot':kroot}
    return dict(L1=L1,L2=L2,R1=R1,R2=R2,circles=tuple(z),scalar=c(1),
                missing=missing,kroot=kroot,witness=witness,cayley_pole=pole)

def signed_kak_left_factored(first,second,core,known_real_spin_trace=False):
    """The v17 left tensor reattachment equals a direct full input lift."""
    return signed_kak(kron(first,second)@core,known_real_spin_trace=known_real_spin_trace)
