"""Full simultaneous open-chain exchange Hamiltonian, t = 1/5."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import mpmath as mp
import numpy as np
here=Path(__file__).resolve().parent
def Hmat():
    def swap(q):
        a=np.eye(8,dtype=int).reshape(2,2,2,8)
        return a.swapaxes(q,q+1).reshape(8,8)
    return 2*(swap(0)+swap(1)-np.eye(8,dtype=int))
def target(i=600):
    assert i==600
    with mp.workdps(150):
        return mp.expm(-mp.j*mp.matrix(Hmat().tolist())/5)
def complex128(i=600):
    return np.asarray(target(i).tolist(),complex)

def gridcheck(R,n=100):
    # Integer Taylor sum with common denominator 5^n n!, using ||H|| <= 6.
    H=Hmat().astype(object)
    d=5**n*factorial(n)
    A=np.zeros((8,8),dtype=object)
    B=A.copy()
    M=np.eye(8,dtype=int).astype(object)
    for k in range(n+1):
        term=M*(d//(5**k*factorial(k)))*(-1)**(k//2)
        if k%2:B-=term
        else:A+=term
        M=H@M
    D=R['denominator']
    residual=max(abs(r*d-v*D) for arr,part in ((A,'real_numerators'),(B,'imag_numerators'))
                            for r,v in zip(np.array(R[part],object).flatten(),arr.flatten()))
    remainder=F(6,5)**(n+1)/factorial(n+1)/(1-F(6,5*(n+2)))
    assert F(residual,d)+D*remainder<F(1,2)
    bound=12*F(residual,d*D)+remainder
    assert bound<F(1,2**64)
    return float(bound)
