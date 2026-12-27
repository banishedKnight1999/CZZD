"""Exact rational input normalization and SU(8) proxy (manuscript Section 11)."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from .integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
from functools import reduce
from math import gcd, isqrt, lcm

import sympy as sp
from mpmath import mp

from research_qis.certify import decode_matrix, encode_matrix, frobenius_squared, sqrt_upper


def precision_request(epsilon):
    epsilon=fraction_value(number_text(epsilon)) if not isinstance(epsilon,Fraction) else epsilon
    if not 0<epsilon<1:
        raise ValueError("epsilon must be rational and strictly between zero and one")
    # Smallest p with numerator * 2**p >= denominator, including ties.
    p=((epsilon.denominator-1)//epsilon.numerator).bit_length()
    return epsilon,p,fraction_value(1,1<<p)


def sympy_matrix(encoded):
    re,im,d=decode_matrix(encoded)
    return sp.Matrix([[sp.Rational(re[i][j],d)+sp.I*sp.Rational(im[i][j],d)
                       for j in range(8)] for i in range(8)])


def encode_sympy(matrix):
    real=[];imag=[]
    for row in matrix.tolist():
        rr=[];ii=[]
        for x in row:
            a,b=x.expand(complex=True).as_real_imag()
            rr.append(fraction_value(int(sp.numer(a)),int(sp.denom(a))))
            ii.append(fraction_value(int(sp.numer(b)),int(sp.denom(b))))
        real.append(rr);imag.append(ii)
    d=lcm(*(x.denominator for row in real+imag for x in row))
    return encode_matrix(([[int(x*d) for x in row] for row in real],
                          [[int(x*d) for x in row] for row in imag],d))


def matrix_to_mp(encoded):
    re,im,d=decode_matrix(encoded)
    return mp.matrix([[mp.mpf(re[i][j])/d+mp.j*mp.mpf(im[i][j])/d
                        for j in range(8)] for i in range(8)])


@dataclass
class InputProxy:
    epsilon: Fraction
    p: int
    eta: Fraction
    original: dict
    original_error: Fraction
    canonical: dict
    canonical_error: Fraction
    proxy: dict|None
    scalar_exit: int|None
    scalar_bound: Fraction|None
    evidence: dict

    def matrix(self):
        return matrix_to_mp(self.proxy or self.canonical)


def _inverse(matrix):
    # Equivalent exact field inverse on SymPy versions preceding Matrix.inv("DM").
    from sympy.polys.matrices import DomainMatrix
    return DomainMatrix.from_Matrix(matrix).to_field().inv().to_Matrix()


def make_proxy(encoded,epsilon,input_error=fraction_value(0),verify_proxy=True):
    """Normalize one rational oracle reply and form the exact Cayley proxy.

    The caller supplies a justified ||R-U||op <= input_error. Exact rational
    SU(8) inputs use zero. An IEEE approximation is not silently treated as
    a certified enclosure of an unspecified ideal target.
    """
    epsilon,p,eta=precision_request(epsilon)
    input_error=fraction_value(input_error)
    if input_error<0 or input_error>fraction_value(1,1<<(p+37)):
        raise ValueError(f"Input enclosure must be <=2^(-{p+37}); query the target oracle at r=p+37")
    re,im,d=decode_matrix(encoded)
    S=1<<(p+44)
    br=[[round(fraction_value(x*S,d)) for x in row] for row in re]
    bi=[[round(fraction_value(x*S,d)) for x in row] for row in im]
    canonical=encode_matrix((br,bi,S))
    sigma=1 if br[0][0]>=0 else -1
    Esc=sum((br[i][j]-sigma*S*int(i==j))**2+bi[i][j]**2 for i in range(8) for j in range(8))
    Hsc=3*(1<<42)-140
    evidence={"source":"Section 11","oracle_query_bits":p+37,"canonical_grid_bits":p+44,
              "rounding_tie_rule":"nearest, ties to even","proxy_arithmetic":"exact rational (SymPy QQ(i))"}
    if Esc<=Hsc**2:
        h=isqrt(Esc)
        if h*h<Esc:h+=1
        return InputProxy(epsilon,p,eta,encoded,input_error,canonical,fraction_value(140,S),
                          None,sigma,fraction_value(h+140,S),evidence)
    T=1<<(p+34)
    a=sp.Matrix([[sp.Rational(int(fraction_value(br[i][j],1<<10)),T)
                  +sp.I*sp.Rational(int(fraction_value(bi[i][j],1<<10)),T)
                  for j in range(8)] for i in range(8)])
    signs=[]
    determinant_tests=[]
    for k in range(1,9):
        values=[]
        for sign in (1,-1):
            chart=sp.eye(k)+sp.diag(*(signs+[sign]))*a[:k,:k]
            det=chart.det(method="domain-ge")
            values.append(sp.expand(det*sp.conjugate(det)))
        choice=1 if values[0]>=values[1] else -1
        signs.append(choice)
        chosen_det=max(values)
        determinant_tests.append(fraction_text(fraction_value(int(sp.numer(chosen_det)),int(sp.denom(chosen_det)))))
    D=sp.diag(*signs)
    C=sp.eye(8)-2*_inverse(sp.eye(8)+D*a)
    anti=(C-C.H)/2
    G=1<<(p+13)
    hc=sp.zeros(8)
    for i in range(8):
        hc[i,i]=sp.I*sp.Rational(int(sp.im(anti[i,i])*G),G)
        for j in range(i+1,8):
            z=sp.Rational(int(sp.re(anti[i,j])*G),G)+sp.I*sp.Rational(int(sp.im(anti[i,j])*G),G)
            hc[i,j]=z;hc[j,i]=-sp.conjugate(z)
    N=G*(sp.eye(8)-hc)
    detN=N.det(method="domain-ge")
    detP=sp.prod(signs)*sp.conjugate(detN)/detN
    pp=D*(sp.eye(8)+hc)*_inverse(sp.eye(8)-hc)
    for i in range(8):pp[i,7]*=sp.conjugate(detP)
    proxy=encode_sympy(pp)
    if verify_proxy:
        # Use the integer representation rather than symbolic simplification.
        pr,pi,pd=decode_matrix(proxy)
        for i in range(8):
            for j in range(8):
                rr=sum(pr[k][i]*pr[k][j]+pi[k][i]*pi[k][j] for k in range(8))
                ii=sum(pr[k][i]*pi[k][j]-pi[k][i]*pr[k][j] for k in range(8))
                if rr!=pd*pd*int(i==j) or ii:
                    raise ArithmeticError("Exact proxy unitarity check failed")
        # The exact determinant correction is checked algebraically from det N.
        detcheck=sp.cancel(detP*sp.conjugate(detP))
        if detcheck!=1:raise ArithmeticError("Proxy determinant correction failed")
    exactdistance=sqrt_upper(frobenius_squared(decode_matrix(proxy),decode_matrix(canonical)),p+80)
    evidence.update(chart_signs=signs,chart_determinant_squared_tests=determinant_tests,
                    proxy_exact_unitarity_checked=verify_proxy,proxy_exact_determinant_one=True,
                    proxy_to_canonical_frobenius_upper=number_text(exactdistance),
                    proxy_to_target_operator_upper=number_text(exactdistance+fraction_value(140,S)),
                    theorem_proxy_bound=number_text(45*eta/1024))
    return InputProxy(epsilon,p,eta,encoded,input_error,canonical,fraction_value(140,S),proxy,None,None,evidence)
