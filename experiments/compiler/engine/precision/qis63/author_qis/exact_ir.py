"""Exact source-word lowering and the single final rounding of Section 15.

All recovered gates remain algebraic through local fusion. Sphere charts use
exact largest-coordinate decisions and exact nearest-integer rounding, including
ties. There is no conversion through a decimal or binary floating-point value.
"""
from fractions import Fraction
from .integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
from functools import reduce
from math import gcd

from .exact_scalar import Real, Complex
from .exact_matrix import Matrix
from .exact_runtime import ar
from .exact_algebra import (I2, as_matrix, axis_to_su2, kron, matrix_quat,
                            tri_matrix)
from .ir import validate_architecture
from .exact_branch_axis import exact_basis
from .exact_branch_rounding import rational_sphere_exact as _encode_sphere
# Both spectator bases obtain the same fixed right Z factor in matrix order.
# The conjugate transpose on the other side cancels it through each A.
SPECTATOR_GAUGES=((20,21,29),(7,24,25),(8,15,17),(3,4,5),(5,12,13))



def local(g1=None, g2=None, g3=None):
    return {'kind':'local', 'gates':[as_matrix(g) if g is not None else ar.eye(2)
                                   for g in (g1,g2,g3)]}


def word_matrix(word):
    out=ar.eye(8)
    for entry in word:
        if entry['kind']=='local':
            factor=kron(*entry['gates'])
        elif entry['kind']=='tri':
            factor=tri_matrix(*entry['axes'],*entry['circles'])
        else:
            raise ValueError('Unknown exact manuscript word factor')
        out=out*factor
    return out


def lower_word(word):
    """Lower exact matrix-order triangles to chronological K,A,...,A,K."""
    expanded=[]
    eight=sum(entry['kind']=='tri' for entry in word)==8
    ordinal=0
    def add_local(gates):
        gates=[as_matrix(g) for g in gates]
        if expanded and expanded[-1]['kind']=='local':
            expanded[-1]['gates']=[a*b for a,b in zip(expanded[-1]['gates'],gates)]
        else:
            expanded.append({'kind':'local','gates':gates})
    for entry in word:
        if entry['kind']=='local':
            add_local(entry['gates'])
        elif entry['kind']=='tri':
            ba,bb=[exact_basis(axis,known_unit=True) for axis in entry['axes']]
            if eight and ordinal<len(SPECTATOR_GAUGES):
                x,y,d=SPECTATOR_GAUGES[ordinal]
                if x*x+y*y!=d*d:raise ArithmeticError('Invalid exact Z frame')
                z=Complex(Fraction(x,d),Fraction(y,d))
                gauge=ar.diag([z,z.conjugate()])
                ba,bb=ba*gauge,bb*gauge
            ordinal+=1
            add_local([I2,ba,bb])
            expanded.append({'kind':'A','circles':tuple(entry['circles'])})
            add_local([I2,ba.H,bb.H])
        else:
            raise ValueError('Unknown exact manuscript word factor')
    if not expanded:
        return {'local_layers':[[ar.eye(2) for _ in range(3)]], 'interaction_layers':[]}
    if expanded[0]['kind']!='local':expanded.insert(0,local())
    if expanded[-1]['kind']!='local':expanded.append(local())
    if any(e['kind']!=('local' if i%2==0 else 'A') for i,e in enumerate(expanded)):
        raise ArithmeticError('Exact lowering did not alternate local and A layers')
    result={'local_layers':[e['gates'] for e in reversed(expanded) if e['kind']=='local'],
            'interaction_layers':[e['circles'] for e in reversed(expanded) if e['kind']=='A']}
    if len(result['interaction_layers'])>8:
        raise ArithmeticError('The manuscript construction exceeded eight A layers')
    return result


def native_matrix(circuit):
    out=ar.eye(8);zaxis=Matrix([0,0,1])
    for i,gates in enumerate(circuit['local_layers']):
        if i:
            out=tri_matrix(zaxis,zaxis,*circuit['interaction_layers'][i-1])*out
        out=kron(*gates)*out
    return out


def rational_sphere_exact(vector,bits,*,with_witness=False,known_unit=False):
    return _encode_sphere(vector,bits,coerce=Real,with_witness=with_witness,known_unit=known_unit)


def encode_native(circuit,p,*,with_evidence=False):
    """One p+24-bit sphere-chart rounding after all exact local fusion."""
    evidence=[]
    def encode(v):
        value,witness=rational_sphere_exact(v,p+24,with_witness=True,known_unit=True)
        evidence.append(witness)
        return value
    encoded={'local_layers':[[encode(matrix_quat(g,known_quaternion=True)) for g in layer]
                             for layer in circuit['local_layers']],
             'interaction_layers':[[encode([z.real,z.imag]) for z in layer]
                                   for layer in circuit['interaction_layers']]}
    if with_evidence:
        return encoded,{'source_section':'15.1','arithmetic':'exact algebraic chart decisions and exact integers',
                        'rounded_factor_count':len(evidence),'factor_witnesses':evidence,
                        'operator_rounding_error_upper':number_text(len(evidence)*fraction_value(16,1<<(p+24)))}
    return encoded


def decode_exact_matrix(encoded):
    """Preserve the rational oracle/proxy matrix without any numerical cast."""
    from research_qis.certify import decode_matrix
    real,imag,denominator=decode_matrix(encoded)
    return Matrix([[Complex(fraction_value(real[i][j],denominator),fraction_value(imag[i][j],denominator))
                    for j in range(len(real[0]))] for i in range(len(real))])
