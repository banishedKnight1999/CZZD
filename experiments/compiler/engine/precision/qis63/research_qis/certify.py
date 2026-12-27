"""Exact, optimizer-independent verifier for rational three-qubit circuits.

The certificate is ||W-U||_op <= ||W-R||_F + input_error.  R is an exact
rational matrix embedded in the certificate.  If input_error > 0, the user must
supply an independently justified enclosure ||U-R||_op <= input_error.
No floating point arithmetic is used in verification.
"""
from __future__ import annotations
import argparse
import json
from fractions import Fraction
from author_qis.integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
from functools import reduce
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter


def fracstr(x):
    x = fraction_value(x)
    return fraction_text(x)


def rational_sphere(vector, bits=48):
    """Round an approximate unit vector to an EXACT rational unit vector.

    Choose the chart opposite its largest absolute coordinate. The returned
    integer numerators satisfy sum(n_i**2) == denominator**2 exactly.
    This function is candidate preparation; verification checks the identity.
    """
    import numpy as np
    v = np.asarray(vector, dtype=float)
    if not np.isfinite(v).all() or np.linalg.norm(v) == 0:
        raise ValueError("invalid sphere vector")
    v = v / np.linalg.norm(v)
    pole = int(np.argmax(np.abs(v)))
    sign = 1 if v[pole] >= 0 else -1
    scale = 1 << bits
    other = [j for j in range(len(v)) if j != pole]
    t = [int(round(scale * v[j] / (1 + sign * v[pole]))) for j in other]
    square = sum(a*a for a in t)
    den = scale*scale + square
    nums = [0] * len(v)
    nums[pole] = sign * (scale*scale - square)
    for j, a in zip(other, t):
        nums[j] = 2*scale*a
    common = reduce(gcd, (abs(a) for a in nums), den)
    return {"numerators": [number_text(a//common) for a in nums], "denominator": number_text(den//common)}


def _sphere(encoded, dimension):
    ns = [integer_value(x) for x in encoded["numerators"]]
    d = integer_value(encoded["denominator"])
    if len(ns) != dimension or d <= 0 or sum(x*x for x in ns) != d*d:
        raise ValueError("gate does not encode an exact unit sphere point")
    return ns, d


def _reduce(mat):
    re, im, den = mat
    common = reduce(gcd, (abs(x) for row in re+im for x in row), den)
    if common > 1:
        re = [[x//common for x in row] for row in re]
        im = [[x//common for x in row] for row in im]
        den //= common
    return re, im, den


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)], [[0]*n for _ in range(n)], 1


def multiply(a, b):
    ar, ai, ad = a
    br, bi, bd = b
    n, mid, cols = len(ar), len(br), len(br[0])
    re = [[sum(ar[i][k]*br[k][j]-ai[i][k]*bi[k][j] for k in range(mid)) for j in range(cols)] for i in range(n)]
    im = [[sum(ar[i][k]*bi[k][j]+ai[i][k]*br[k][j] for k in range(mid)) for j in range(cols)] for i in range(n)]
    return _reduce((re, im, ad*bd))


def tensor(a, b):
    ar, ai, ad = a
    br, bi, bd = b
    re, im = [], []
    for i in range(len(ar)):
        for k in range(len(br)):
            rr, ii = [], []
            for j in range(len(ar[0])):
                for l in range(len(br[0])):
                    rr.append(ar[i][j]*br[k][l]-ai[i][j]*bi[k][l])
                    ii.append(ar[i][j]*bi[k][l]+ai[i][j]*br[k][l])
            re.append(rr)
            im.append(ii)
    return _reduce((re, im, ad*bd))


def local_gate(encoded):
    (w,x,y,z), d = _sphere(encoded, 4)
    return [[w,y],[-y,w]], [[z,x],[x,-z]], d


def reconstruct(encoded):
    local = encoded["local_layers"]
    interactions = encoded["interaction_layers"]
    m = len(interactions)
    if m > 8 or len(local) != m+1 or any(len(k)!=3 for k in local):
        raise ValueError("invalid 3-qubit <=8-A architecture")
    w = identity(8)
    for layer in range(m+1):
        if layer:
            phases = [_sphere(c,2) for c in interactions[layer-1]]
            if len(phases) != 3:
                raise ValueError("an A instruction requires three circles")
            ds = phases[0][1]*phases[1][1]*phases[2][1]
            rr, ii = [[0]*8 for _ in range(8)], [[0]*8 for _ in range(8)]
            for basis in range(8):
                z = [1-2*((basis>>(2-j))&1) for j in range(3)]
                real, imag = 1, 0
                for ((c,s),_), (j,k) in zip(phases,[(0,1),(0,2),(1,2)]):
                    s *= z[j]*z[k]
                    real, imag = real*c-imag*s, real*s+imag*c
                rr[basis][basis], ii[basis][basis] = real, imag
            w = multiply(_reduce((rr,ii,ds)),w)
        k = local_gate(local[layer][0])
        k = tensor(k,local_gate(local[layer][1]))
        k = tensor(k,local_gate(local[layer][2]))
        w = multiply(k,w)
    return w


def encode_matrix(mat):
    re, im, den = _reduce(mat)
    return {"real_numerators":[[number_text(x) for x in row] for row in re],
            "imag_numerators":[[number_text(x) for x in row] for row in im],
            "denominator":number_text(den)}


def decode_matrix(obj):
    re = [[integer_value(x) for x in row] for row in obj["real_numerators"]]
    im = [[integer_value(x) for x in row] for row in obj["imag_numerators"]]
    d = integer_value(obj["denominator"])
    if len(re)!=8 or len(im)!=8 or any(len(x)!=8 for x in re+im) or d<=0:
        raise ValueError("invalid 8x8 rational matrix")
    return _reduce((re,im,d))


def exact_float_matrix(matrix):
    """Lift IEEE input entries to their exact dyadic values, not decimal text."""
    import numpy as np
    arr = np.asarray(matrix,dtype=complex)
    if arr.shape!=(8,8) or not np.isfinite(arr).all():
        raise ValueError("input must be a finite 8x8 matrix")
    r = [[Fraction(float(x.real)) for x in row] for row in arr]
    i = [[Fraction(float(x.imag)) for x in row] for row in arr]
    d = max(x.denominator for row in r+i for x in row)
    return encode_matrix(([[x.numerator*(d//x.denominator) for x in row] for row in r],
                          [[x.numerator*(d//x.denominator) for x in row] for row in i],d))


def to_numpy(mat):
    import numpy as np
    if isinstance(mat,dict):
        mat=decode_matrix(mat)
    re,im,den=mat
    return np.array([[complex(float(fraction_value(re[i][j],den)),float(fraction_value(im[i][j],den))) for j in range(len(re[0]))] for i in range(len(re))])


def frobenius_squared(a,b):
    ar,ai,ad=a
    br,bi,bd=b
    common=gcd(ad,bd)
    a_scale,b_scale=bd//common,ad//common
    den=ad*a_scale
    ss=sum((ar[i][j]*a_scale-br[i][j]*b_scale)**2+(ai[i][j]*a_scale-bi[i][j]*b_scale)**2 for i in range(8) for j in range(8))
    return fraction_value(ss,den*den)


def sqrt_upper(value,bits=80):
    value=fraction_value(value)
    if value<0:
        raise ValueError("negative squared norm")
    scale=1<<bits
    target=value.numerator*scale*scale
    k=isqrt(target//value.denominator)
    if k*k*value.denominator<target:
        k+=1
    return fraction_value(k,scale)


def verify_certificate(certificate, strict_bound=True):
    """Recompute proof from target and gates. Never trust stored claimed bounds."""
    started=perf_counter()
    schema=certificate.get('schema')
    circuit=certificate['circuit']
    if schema=='qis-a-rational-certificate-v1':
        if 'instructions' in circuit:
            raise ValueError('native certificate cannot contain a general instruction stream')
        w=reconstruct(circuit)
        architecture='native_eight_A'
        entanglers=len(circuit['interaction_layers'])
        local_count=3*len(circuit['local_layers'])
        special_unitary=True
    elif schema=='qis-general-rational-certificate-v1':
        if 'instructions' not in circuit or 'interaction_layers' in circuit or 'local_layers' in circuit:
            raise ValueError('general certificate requires an unambiguous instruction stream')
        w=reconstruct_general(circuit)
        architecture='general_baseline'
        entanglers=sum(i['kind'] in ('A','CZ','ZZ') for i in circuit['instructions'])
        local_count=sum(i['kind']=='local' for i in circuit['instructions'])
        # All supported non-scalar instructions have determinant one in dimension8.
        a,b,d=1,0,1
        for ins in circuit['instructions']:
            if ins['kind']=='scalar':
                (c,ss),dd=_sphere(ins['phase'],2)
                a,b,d=a*c-b*ss,a*ss+b*c,d*dd
                g=gcd(gcd(abs(a),abs(b)),d);a//=g;b//=g;d//=g
        rr,ii=1,0
        for _ in range(8):rr,ii=rr*a-ii*b,rr*b+ii*a
        special_unitary=(rr==d**8 and ii==0)
    else:
        raise ValueError('unknown certificate schema')
    target=decode_matrix(certificate["target"])
    enclosure=fraction_value(certificate.get("input_error","0"))
    tol=fraction_value(certificate["tolerance"])
    if enclosure<0 or not 0<tol<1:
        raise ValueError("invalid tolerance or input enclosure")
    ss=frobenius_squared(w,target)
    # This exact squared comparison is the acceptance decision; no sqrt involved.
    budget=tol-enclosure
    passed=budget>0 and (ss<budget*budget if strict_bound else ss<=budget*budget)
    bits=max(80,tol.denominator.bit_length()+16)
    bound=sqrt_upper(ss,bits)+enclosure
    if passed and not strict_bound and ss==budget*budget:
        bound=tol
    else:
        while passed and bound>=tol:
            bits+=32
            bound=sqrt_upper(ss,bits)+enclosure
    return {"passed":bool(passed), "operator_norm_bound":fracstr(bound),
            "comparison":"strict" if strict_bound else "non-strict",
            "input_enclosure_is_external_premise":enclosure>0,
            "architecture":architecture,"interaction_count":entanglers,
            "local_gate_count":local_count,"exact_unitarity":True,
            "exact_special_unitarity":special_unitary,
            "rational_circuit_denominator_bits":w[2].bit_length(),
            "rational_target_denominator_bits":target[2].bit_length(),
            "squared_residual_numerator_bits":ss.numerator.bit_length(),
            "verification_seconds":perf_counter()-started}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    args=parser.parse_args()
    obj=json.loads(args.certificate.read_text())
    result=verify_certificate(obj)
    print(json.dumps(result,indent=2))
    raise SystemExit(0 if result["passed"] else 1)



def reconstruct_general(encoded):
    """Exact baseline verifier for local SU(2), ZZ, CZ, A and scalar phases.

    A scalar phase is retained, never optimized away. The resulting baseline
    matrix is exactly unitary; rounding a scalar phase need not preserve det=1.
    Native eight-A certificates should use reconstruct(), which enforces budget.
    """
    w=identity(8)
    for ins in encoded['instructions']:
        kind=ins['kind']
        if kind=='local':
            q=int(ins['qubit'])
            if q not in range(3):raise ValueError('invalid local qubit')
            gates=[identity(2) for _ in range(3)]; gates[q]=local_gate(ins['gate'])
            g=tensor(tensor(gates[0],gates[1]),gates[2])
        elif kind in ['CZ','ZZ','scalar','A']:
            rr,ii=[[0]*8 for _ in range(8)],[[0]*8 for _ in range(8)]
            if kind=='scalar':
                (c,s),d=_sphere(ins['phase'],2)
                for b in range(8):rr[b][b],ii[b][b]=c,s
            elif kind=='CZ':
                q,k=ins['qubits']
                if q==k or q not in range(3) or k not in range(3):raise ValueError('invalid CZ pair')
                d=1
                for b in range(8):rr[b][b]=1-2*(((b>>(2-q))&1)*((b>>(2-k))&1))
            elif kind=='ZZ':
                q,k=ins['qubits']; (c,s),d=_sphere(ins['phase'],2)
                if q==k or q not in range(3) or k not in range(3):raise ValueError('invalid ZZ pair')
                for b in range(8):
                    z=(1-2*((b>>(2-q))&1))*(1-2*((b>>(2-k))&1))
                    rr[b][b],ii[b][b]=c,s*z
            else:
                circles=[_sphere(c,2) for c in ins['phases']]
                if len(circles)!=3:raise ValueError('invalid A')
                d=circles[0][1]*circles[1][1]*circles[2][1]
                for b in range(8):
                    z=[1-2*((b>>(2-j))&1) for j in range(3)]
                    c,s=1,0
                    for ((ca,sa),_), (q,k) in zip(circles,[(0,1),(0,2),(1,2)]):
                        sa*=z[q]*z[k]; c,s=c*ca-s*sa,c*sa+s*ca
                    rr[b][b],ii[b][b]=c,s
            g=_reduce((rr,ii,d))
        else:raise ValueError(f'unsupported baseline instruction {kind}')
        w=multiply(g,w)
    return w


if __name__=="__main__":
    main()
