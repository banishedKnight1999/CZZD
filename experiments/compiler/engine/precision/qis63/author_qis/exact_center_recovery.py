"""Exact algebraic implementation of manuscript recovery identities.

Zero branches use exact equality, including degenerate axes and central sectors.
Only the complete circuit is rounded, by exact_ir in manuscript Section 15.
The legacy optional tolerance argument accepts only None or zero; it cannot
introduce a numerical branch threshold.
"""
from .exact_runtime import ar
from .exact_algebra import (I2,X,Y,Z,PAULI,as_matrix,trace,kron,frob,unit,dot,cross,
    quat_matrix,matrix_quat,pauli_axis,axis_from_matrix,axis_to_su2,rotation,
    circle_sqrt,tri_matrix,block_diag,signed_kak)
from .exact_invariants import require_checks

EZ=ar.matrix([0,0,1])

def _circle(z):
    z=ar.mpc(z)
    if not z:raise ValueError('A circle coordinate cannot vanish')
    return z/abs(z)

def _tol(tolerance):
    if tolerance not in (None,0):
        raise ValueError("Exact recovery does not accept a numerical zero tolerance")
    return ar.mpf(0)

def _word_matrix(word):
    out=ar.eye(8)
    for item in word:
        if item['kind']=='local':factor=kron(*item['gates'])
        elif item['kind']=='tri':factor=tri_matrix(*item['axes'],*item['circles'])
        else:raise ValueError('Unsupported word entry')
        out=out*factor
    return out

def common_meridian_bases(left_axis,right_axis,tolerance=None,*,known_unit=False,
                          verify_identities=True):
    """Section10.2 shared Z(xi) RY(l/r) bases for two coplanar axes.

    Both bases send Z to their requested axes. The common horizontal meridian
    ensures L^dagger Z(conj(p))R = conj(L^dagger Z(p)R).
    """
    # The shared axes were normalized by the left/right recoveries. Keeping
    # these exact unit vectors avoids taking another algebraic square root.
    tol=_tol(tolerance);left=ar.matrix(left_axis);right=ar.matrix(right_axis)
    if not known_unit and (dot(left,left)!=1 or dot(right,right)!=1):
        raise ValueError('Shared meridian bases require exact unit axes')
    plane_residual=(abs(dot(cross(left,right),EZ)) if verify_identities else None)
    horizontal=ar.matrix([left[0],left[1],0])
    if dot(horizontal,horizontal)==0:
        horizontal=ar.matrix([right[0],right[1],0])
    if dot(horizontal,horizontal)==0:horizontal=ar.matrix([1,0,0])
    horizontal=unit(horizontal)
    xi=circle_sqrt(horizontal[0]-ar.j*horizontal[1])
    common=rotation(Z,xi)
    bases=[];circles=[]
    for axis in (left,right):
        # Coplanarity and unit norms prove this pair lies on the unit circle.
        z2=axis[2]-ar.j*dot(axis,horizontal)
        z=circle_sqrt(z2);circles.append(z);bases.append(common*rotation(Y,z))
    residuals=([frob(b*Z*b.H-pauli_axis(a)) for b,a in zip(bases,(left,right))]
               if verify_identities else None)
    return {'left':bases[0],'right':bases[1],'meridian':horizontal,'xi':xi,
            'real_rotation_circles':tuple(circles),'coplanarity_residual':plane_residual,
            'axis_residuals':residuals}

def signed_euler(su2,tolerance=None,*,verify_identities=True):
    """Equations10.3--10.4, including either zero upper-row entry."""
    tol=_tol(tolerance);g=as_matrix(su2);z,w=g[0,0],g[0,1]
    az,aw=abs(z),abs(w)
    hz=z/az if az>tol else ar.mpc(1)
    hw=w/aw if aw>tol else ar.mpc(1)
    middle=ar.matrix([[az,aw],[-aw,az]])
    u=circle_sqrt(hz*hw);v=hz*ar.conj(u)
    reconstructed=(rotation(Z,u)*middle*rotation(Z,v) if verify_identities else None)
    return {'u':u,'v':v,'middle':middle,'matrix':reconstructed,
            'residual':(frob(reconstructed-g) if verify_identities else None),
            'upper_row_zero_branches':(az<=tol,aw<=tol)}

def balanced_center(c):
    c=list(map(ar.mpc,c))
    if len(c)==2:c=[c[0],c[1],ar.j*ar.conj(c[1]),ar.j*ar.conj(c[0])]
    if len(c)!=4:raise ValueError('Need two free circles or four ordered balanced circles')
    re=ar.diag([ar.re(z) for z in c]);im=ar.diag([ar.im(z) for z in c])
    out=ar.zeros(8)
    out[:4,:4]=re;out[:4,4:]=-im;out[4:,:4]=im;out[4:,4:]=re
    return out

def recover_center(c,nL,mL,zL,nR,mR,zE,scalar_phases=None,tolerance=None,*,verify_identities=True):
    """Assemble Eq10.5 and the linked scalar joins10.6--10.7.

    c=(c0,c1,i*conj(c1),i*conj(c0)) in the selected order. Shared EL and ER
    use positive-exponent rotations. The center contains exactly two triangles,
    and its middle local control gate is exactly I (canonical K4 control).
    """
    tol=_tol(tolerance);c=list(map(ar.mpc,c))
    if len(c)==2:c=[c[0],c[1],ar.j*ar.conj(c[1]),ar.j*ar.conj(c[0])]
    if len(c)!=4:raise ValueError('Expected balanced circle tuple of length4')
    J0=(1+ar.j)/ar.sqrt(2);s0=circle_sqrt(c[0]);s1=circle_sqrt(c[1])
    # The overline covers BOTH factors in the actual PDF Eq10.1.
    p0=ar.conj(J0);p1=J0*ar.conj(s0*s1);p2=ar.conj(s0)*s1
    q=common_meridian_bases(nL,nR,tol,known_unit=True,verify_identities=verify_identities)
    b=common_meridian_bases(mL,mR,tol,known_unit=True,verify_identities=verify_identities)
    eq=signed_euler(q['left'].H*rotation(Z,p1)*q['right'],tol,
                    verify_identities=verify_identities)
    eb=signed_euler(b['left'].H*rotation(Z,p2)*b['right'],tol,
                    verify_identities=verify_identities)
    f=rotation(X,J0)
    control_left=rotation(Y,p0)*f;control_right=f.H
    phase_target_left=ar.eye(8);phase_target_right=ar.eye(8);mu=ar.mpc(1)
    scalar_link_residual=ar.mpf(0)
    if scalar_phases is not None:
        u0,u1,v0,v1=map(ar.mpc,scalar_phases)
        scalar_link_residual=(abs(u0*u1*v0*v1-1) if verify_identities else None)
        mu=circle_sqrt(u0*u1)
        control_left=rotation(Z,u0*ar.conj(mu))*control_left
        control_right=control_right*rotation(Z,mu*v0)
        if verify_identities:
            phase_target_left=kron(ar.diag([u0,u1]),ar.eye(4))
            phase_target_right=kron(ar.diag([v0,v1]),ar.eye(4))
    word=[
      {'kind':'local','gates':[control_left,q['left'],b['left']]},
      {'kind':'tri','axes':(EZ,EZ),'circles':(eq['u'],eb['u'],ar.mpc(zL))},
      {'kind':'local','gates':[ar.eye(2),eq['middle'],eb['middle']]},
      {'kind':'tri','axes':(EZ,EZ),'circles':(eq['v'],eb['v'],ar.mpc(zE))},
      {'kind':'local','gates':[control_right,q['right'].H,b['right'].H]},
    ]
    EL=rotation(kron(pauli_axis(nL),pauli_axis(mL)),zL)
    ER=rotation(kron(pauli_axis(nR),pauli_axis(mR)),zE)
    matrix=target=None
    checks={'identity_verification':'not_requested'}
    if verify_identities:
        target=phase_target_left*kron(I2,EL)*balanced_center(c)*kron(I2,ER)*phase_target_right
        matrix=_word_matrix(word)
        identity_readings=(p0*p1*p2,p0*p1*ar.conj(p2),p0*ar.conj(p1)*p2,p0*ar.conj(p1)*ar.conj(p2))
        checks={'balance':max(abs(c[2]-ar.j*ar.conj(c[1])),abs(c[3]-ar.j*ar.conj(c[0]))),
          'half_angle_identity':max(abs(x-ar.conj(y)) for x,y in zip(identity_readings,c)),
          'first_spectator_coplanarity':q['coplanarity_residual'],
          'second_spectator_coplanarity':b['coplanarity_residual'],
          'first_signed_euler':eq['residual'],'second_signed_euler':eb['residual'],
          'scalar_phase_link':scalar_link_residual,'full_matrix':frob(matrix-target),
          'middle_control_identity':frob(word[2]['gates'][0]-I2)}
        require_checks(checks)
    return {'word':word,'word_matrix_order':word,'word_chronological':list(reversed(word)),
      'matrix':matrix,'target_matrix':target,'interaction_count':2,
      'checks':checks,'diagnostics':checks,'EL':EL,'ER':ER,'p':(p0,p1,p2),'spectator_q':q,'spectator_b':b,
      'euler_q':eq,'euler_b':eb,'mu':mu,'arithmetic':'exact algebraic scalars; exact zero and sign predicates'}
