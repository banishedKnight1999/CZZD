"""Complete source certificate checks, including manuscript Section 15.4.

This module is independent of numerical synthesis. It uses exact integer and
rational arithmetic to validate the input contract, canonical grid, both output
budgets, Eq. (15.7), and the literal short-grid target-row reverse calculation.
The Section 11.2 zero-interaction scalar exit retains its own exact certificate.
"""
from __future__ import annotations

from fractions import Fraction
from .integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
from math import gcd,isqrt
from time import perf_counter

from research_qis.certify import (decode_matrix,encode_matrix,frobenius_squared,
                                  reconstruct,sqrt_upper)
from .certification import _verify_author_certificate_core as verify_author_certificate
from .input_proxy import precision_request


def _truncate_ratio(n,d):
    if d<=0:raise ValueError('Positive denominator required')
    return n//d if n>=0 else -((-n)//d)


def _nearest_ratio(n,d):
    """Nearest integer, ties to even, using integer arithmetic only."""
    if d<=0:raise ValueError('Positive denominator required')
    q,r=divmod(abs(n),d)
    if 2*r>d or (2*r==d and q%2):q+=1
    return q if n>=0 else -q


def _ceil_sqrt(n):
    if n<0:raise ValueError('Negative squared radius')
    root=isqrt(n)
    return root+int(root*root<n)


def _sphere(encoded,dimension):
    ns=[integer_value(x) for x in encoded['numerators']];d=integer_value(encoded['denominator'])
    if len(ns)!=dimension or d<=0 or sum(x*x for x in ns)!=d*d:
        raise ValueError('Invalid exact integer sphere identity')
    return ns,d


def _gmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def _gsub(a,b):return a[0]-b[0],a[1]-b[1]


def _gexact_div(a,b):
    norm=b[0]*b[0]+b[1]*b[1]
    if not norm:raise ZeroDivisionError('Zero Gaussian divisor')
    real=a[0]*b[0]+a[1]*b[1];imag=a[1]*b[0]-a[0]*b[1]
    if real%norm or imag%norm:
        raise ArithmeticError('Non-exact Gaussian division in Bareiss determinant')
    return real//norm,imag//norm


def gaussian_integer_determinant(real,imag):
    """Fraction-free determinant over Gaussian integers, with exact row pivots."""
    n=len(real)
    if len(imag)!=n or any(len(row)!=n for row in real+imag):
        raise ValueError('Square Gaussian-integer matrix required')
    if not n:return 1,0
    a=[[(int(real[i][j]),int(imag[i][j])) for j in range(n)] for i in range(n)]
    previous=(1,0);sign=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if a[i][k]!=(0,0)),None)
        if pivot is None:return 0,0
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];sign=-sign
        value=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numerator=_gsub(_gmul(value,a[i][j]),_gmul(a[i][k],a[k][j]))
                a[i][j]=_gexact_div(numerator,previous)
            a[i][k]=(0,0)
        previous=value
    return sign*a[-1][-1][0],sign*a[-1][-1][1]


def validate_exact_su8(encoded):
    """Prove a zero-error rational target is in SU(8), or raise ValueError."""
    re,im,d=decode_matrix(encoded)
    for i in range(8):
        for j in range(8):
            real=sum(re[k][i]*re[k][j]+im[k][i]*im[k][j] for k in range(8))
            imag=sum(re[k][i]*im[k][j]-im[k][i]*re[k][j] for k in range(8))
            if real!=d*d*int(i==j) or imag:
                raise ValueError('Zero-error target fails exact SU(8) unitarity validation')
    dr,di=gaussian_integer_determinant(re,im)
    if dr!=d**8 or di:
        raise ValueError('Zero-error target fails exact SU(8) determinant-one validation')
    return {'passed':True,'unitarity_checked_with_gaussian_integers':True,
            'determinant_checked_with_fraction_free_elimination':True,
            'exact_determinant':'1','external_input_enclosure':False}


def _canonical_from_original(encoded,p):
    re,im,d=decode_matrix(encoded);S=1<<(p+44)
    br=[[_nearest_ratio(x*S,d) for x in row] for row in re]
    bi=[[_nearest_ratio(x*S,d) for x in row] for row in im]
    return br,bi,S


def _right_local_adjoint(hr,hi,qubit,gate,scale):
    ns,d=_sphere(gate,4)
    w,x,y,z=[_truncate_ratio(n*scale,d) for n in ns]
    mask=1<<(2-qubit)
    for row in range(8):
        for lo in range(8):
            if lo&mask:continue
            high=lo|mask
            ar,ai,br,bi=hr[row][lo],hi[row][lo],hr[row][high],hi[row][high]
            hr[row][lo]=_nearest_ratio(w*ar+z*ai+y*br+x*bi,scale)
            hi[row][lo]=_nearest_ratio(w*ai-z*ar+y*bi-x*br,scale)
            hr[row][high]=_nearest_ratio(-y*ar+x*ai+w*br-z*bi,scale)
            hi[row][high]=_nearest_ratio(-y*ai-x*ar+w*bi+z*br,scale)


def _right_interaction_adjoint(hr,hi,circles,scale):
    if len(circles)!=3:raise ValueError('Three circles required for an A layer')
    truncated=[]
    for circle in circles:
        ns,d=_sphere(circle,2)
        truncated.append(tuple(_truncate_ratio(n*scale,d) for n in ns))
    denominator=scale**3
    for col in range(8):
        z=[1-2*((col>>(2-j))&1) for j in range(3)]
        real,imag=1,0
        for (c,s),(j,k) in zip(truncated,((0,1),(0,2),(1,2))):
            s=-s*z[j]*z[k]
            real,imag=real*c-imag*s,real*s+imag*c
        for row in range(8):
            ar,ai=hr[row][col],hi[row][col]
            hr[row][col]=_nearest_ratio(ar*real-ai*imag,denominator)
            hi[row][col]=_nearest_ratio(ar*imag+ai*real,denominator)


def reverse_short_grid_certificate(circuit,canonical_input,epsilon):
    """Literal Eqs. (15.8)--(15.9), using target rows times W†.

    The supplied canonical input must satisfy the Section 11 enclosure; the
    complete verifier below checks that link. All arithmetic here is exact.
    ``within_manuscript_budget`` is diagnostic for the separate scalar exit.
    """
    _,p,eta=precision_request(epsilon)
    local=circuit['local_layers'];interactions=circuit['interaction_layers'];s=len(interactions)
    if s>8 or len(local)!=s+1 or any(len(layer)!=3 for layer in local):
        raise ValueError('Expected native <=8-A three-qubit architecture')
    cr,ci,cd=decode_matrix(canonical_input)
    if sum(x*x for row in cr+ci for x in row)>=9*cd*cd:
        raise ValueError('Section 15.4 requires canonical Frobenius norm below three')
    scale=1<<(p+17);S=1<<(p+44)
    hr=[[_nearest_ratio(x*scale,cd) for x in row] for row in cr]
    hi=[[_nearest_ratio(x*scale,cd) for x in row] for row in ci]
    # W† = K0† A1† K1† ... As† Ks†. Each local tensor is applied
    # as three individual adjoint factors, with a matrix rounding after each.
    for k,layer in enumerate(local):
        if k:_right_interaction_adjoint(hr,hi,interactions[k-1],scale)
        for qubit,gate in enumerate(layer):_right_local_adjoint(hr,hi,qubit,gate,scale)
    l=3*(s+1);allowance=12+18*l+30*s
    radius_squared=sum((hr[i][j]-scale*int(i==j))**2+hi[i][j]**2
                       for i in range(8) for j in range(8))
    radius=_ceil_sqrt(radius_squared)
    bound=fraction_value(radius+allowance,scale)+fraction_value(12,S)+fraction_value(1,1<<(p+37))
    threshold=3*eta/4
    return {'source_section':'15.4','arithmetic':'exact integers and rationals',
            'row_action':'canonical_input * W_adjoint',
            'factor_coordinate_rounding':'truncate toward zero',
            'matrix_rounding':'nearest, ties to even',
            'matrix_rounding_count':1+l+s,'local_factor_count':l,'A_count':s,
            'p':p,'s0':number_text(scale),'S':number_text(S),'e0':allowance,
            'R0':number_text(radius_squared),'ceil_sqrt_R0':number_text(radius),
            'integer_sqrt_checked':radius_squared<=radius*radius and
                                  (not radius or (radius-1)**2<radius_squared),
            'operator_norm_bound':number_text(bound),'manuscript_output_budget':number_text(threshold),
            'within_manuscript_budget':bound<=threshold,
            'H_rev_real_numerators':[[number_text(x) for x in row] for row in hr],
            'H_rev_imag_numerators':[[number_text(x) for x in row] for row in hi]}


def _scalar_exit_certificate(dense,br,bi,S,p,eta):
    wr,wi,wd=dense
    sigma=1 if br[0][0]>=0 else -1
    if any(wr[i][j]!=sigma*wd*int(i==j) or wi[i][j] for i in range(8) for j in range(8)):
        raise ValueError('A zero-A author output must equal the selected Section 11.2 scalar')
    squared=sum((br[i][j]-sigma*S*int(i==j))**2+bi[i][j]**2
                for i in range(8) for j in range(8))
    threshold=3*(1<<42)-140
    if squared>threshold*threshold:raise ValueError('Section 11.2 scalar-exit threshold failed')
    radius=_ceil_sqrt(squared);bound=fraction_value(radius+140,S)
    if bound>3*eta/4:raise ValueError('Scalar certificate exceeds the manuscript budget')
    return {'source_section':'11.2','passed':True,'scalar':sigma,
            'E_sc':number_text(squared),'ceil_sqrt_E_sc':number_text(radius),
            'operator_norm_bound':number_text(bound),'manuscript_output_budget':number_text(3*eta/4)}


def verify_complete_author_certificate(cert):
    """Recompute every acceptance claim without trusting saved proof booleans.

    For a zero-error target, exact SU(8) membership is mandatory. A nonzero
    target enclosure remains an explicitly reported external premise.
    The return value is JSON serializable; failures raise ValueError.
    """
    started=perf_counter()
    epsilon,p,eta=precision_request(cert['tolerance'])
    delta=fraction_value(cert.get('input_error','0'))
    if not 0<=delta<=fraction_value(1,1<<(p+37)):
        raise ValueError('Original input enclosure violates the Section 11 oracle budget')
    domain=(validate_exact_su8(cert['target']) if not delta else
            {'passed':True,'external_input_enclosure':True,
             'condition':'A justified enclosure to a target in SU(8) is supplied by the caller'})
    core=verify_author_certificate(cert)
    if not core['passed']:raise ValueError('Main exact epsilon certificate failed')
    br,bi,S=_canonical_from_original(cert['target'],p)
    canonical=encode_matrix((br,bi,S))
    if decode_matrix(cert['canonical_input'])!=decode_matrix(canonical):
        raise ValueError('Saved canonical input is not the prescribed rounding of the original reply')
    canonical_error=fraction_value(140,S)
    if fraction_value(cert['canonical_input_error'])!=canonical_error:
        raise ValueError('Saved canonical-input enclosure differs from Section 11.1')
    reply_grid_squared=frobenius_squared(decode_matrix(cert['target']),decode_matrix(canonical))
    if reply_grid_squared>fraction_value(12,S)**2:
        raise ValueError('Original-reply to canonical-grid rounding bound failed')
    if reply_grid_squared>(canonical_error-delta)**2:
        raise ValueError('Canonical grid and original enclosure are not linked by the stated bound')
    dense=reconstruct(cert['circuit'])
    original_squared=frobenius_squared(dense,decode_matrix(cert['target']))
    canonical_squared=frobenius_squared(dense,decode_matrix(canonical))
    paperbudget=3*eta/4
    if original_squared>(paperbudget-delta)**2:
        raise ValueError('Original-input manuscript 3 eta /4 budget failed')
    if canonical_squared>(paperbudget-canonical_error)**2:
        raise ValueError('Canonical-input manuscript 3 eta /4 budget failed')
    wr,wi,m=dense
    A0=sum(x*x for row in br+bi for x in row)+8*S*S
    T0=sum(br[i][j]*wr[i][j]+bi[i][j]*wi[i][j] for i in range(8) for j in range(8))
    numerator=A0*m-2*S*T0;denominator=S*S*m
    if numerator<0 or fraction_value(numerator,denominator)!=canonical_squared:
        raise ValueError('Exact Eq. (15.7) norm identity failed')
    if canonical_squared>=(eta-fraction_value(1,1<<(p+36)))**2:
        raise ValueError('Section 15.3 strict canonical reconstruction threshold failed')
    reverse=reverse_short_grid_certificate(cert['circuit'],canonical,epsilon)
    if len(cert['circuit']['interaction_layers']):
        if not reverse['within_manuscript_budget']:
            raise ValueError('Literal Section 15.4 reverse bound exceeds 3 eta /4')
        reverse['threshold_required']=True
        selected_bound=reverse['operator_norm_bound'];scalar=None
    else:
        scalar=_scalar_exit_certificate(dense,br,bi,S,p,eta)
        reverse['threshold_required']=False
        reverse['applicability']='diagnostic; Section 11.2 supplies the scalar-exit certificate'
        selected_bound=scalar['operator_norm_bound']
    return {'passed':True,'source_sections':['11.1','11.2','15.3','15.4'],
            'main_exact_verification':core,'input_domain':domain,
            'canonical_grid_recomputed':True,'canonical_enclosure_link_checked':True,
            'reply_to_grid_frobenius_squared':number_text(reply_grid_squared),
            'canonical_input_error':number_text(canonical_error),
            'original_input_manuscript_budget_passed':True,
            'canonical_input_manuscript_budget_passed':True,
            'manuscript_output_budget':number_text(paperbudget),
            'equation_15_7':{'identity_checked':True,'nonnegative_numerator':True,
                             'A0':number_text(A0),'T0':number_text(T0),'m':number_text(m),
                             'numerator':number_text(numerator),'denominator':number_text(denominator),
                             'squared_frobenius_norm':number_text(canonical_squared),
                             'strict_section_15_3_threshold_passed':True},
            'reverse_certificate':reverse,'scalar_exit_certificate':scalar,
            'source_operator_norm_bound':selected_bound,
            'verification_seconds':perf_counter()-started}
