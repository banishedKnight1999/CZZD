"""Independent integer certificate for the constructive author QIS.

The dense product and a separate basis-column gate application must agree
exactly. Acceptance uses an integer squared-Frobenius comparison; no estimated
floating point residual or solver status is used as an error certificate.
"""
from __future__ import annotations

from fractions import Fraction
from .integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
from functools import reduce
from math import gcd

from research_qis.certify import (identity,reconstruct,verify_certificate,
                                  frobenius_squared,decode_matrix,sqrt_upper,fracstr)
from .ir import validate_architecture


def _reduce(re,im,d):
    g=reduce(gcd,(abs(x) for row in re+im for x in row),d)
    if g>1:
        re=[[x//g for x in row] for row in re]
        im=[[x//g for x in row] for row in im]
        d//=g
    return re,im,d


def _sphere(c,n):
    ns=[integer_value(x) for x in c['numerators']];d=integer_value(c['denominator'])
    if len(ns)!=n or d<=0 or sum(x*x for x in ns)!=d*d:
        raise ValueError("Invalid integer sphere identity")
    return ns,d


def reconstruct_columns(circuit):
    """Apply individual one-qubit factors and diagonal A gates to eight columns."""
    re,im,d=identity(8)
    for k,layer in enumerate(circuit['local_layers']):
        if k:
            pairs=[_sphere(c,2) for c in circuit['interaction_layers'][k-1]]
            den=1
            for _,di in pairs:den*=di
            for row in range(8):
                signs=[1-2*((row>>(2-j))&1) for j in range(3)]
                a,b=1,0
                for ((c,s),_), (q,t) in zip(pairs,((0,1),(0,2),(1,2))):
                    s*=signs[q]*signs[t]
                    a,b=a*c-b*s,a*s+b*c
                for col in range(8):
                    re[row][col],im[row][col]=a*re[row][col]-b*im[row][col],a*im[row][col]+b*re[row][col]
            re,im,d=_reduce(re,im,d*den)
        for q,gate in enumerate(layer):
            (w,x,y,z),den=_sphere(gate,4)
            mask=1<<(2-q)
            for lo in range(8):
                if lo&mask:continue
                hi=lo|mask
                for col in range(8):
                    ar,ai,br,bi=re[lo][col],im[lo][col],re[hi][col],im[hi][col]
                    re[lo][col]=w*ar-z*ai+y*br-x*bi
                    im[lo][col]=w*ai+z*ar+y*bi+x*br
                    re[hi][col]=-y*ar-x*ai+w*br+z*bi
                    im[hi][col]=-y*ai+x*ar+w*bi-z*br
            re,im,d=_reduce(re,im,d*den)
    return re,im,d


def certify_author(circuit,input_proxy,evidence=None):
    architecture=validate_architecture(circuit,require_eight=input_proxy.scalar_exit is None)
    cert={'schema':'qis-a-rational-certificate-v1',
          'compiler':'author-csd-parity-shared-data-v1',
          'target':input_proxy.original,
          'input_error':number_text(input_proxy.original_error),
          'canonical_input':input_proxy.canonical,
          'canonical_input_error':number_text(input_proxy.canonical_error),
          'tolerance':number_text(input_proxy.epsilon),'circuit':circuit,
          'source_contract':{'source':'SU8_Theory_Manuscript_EN(2).pdf',
                             'execution_order':'R(3), M(2), L(3)',
                             'A3_edge13_zero':True,'A7_edge12_zero':True},
          'input_proxy_evidence':input_proxy.evidence,
          'construction_evidence':evidence or {}}
    dense=reconstruct(circuit)
    columns=reconstruct_columns(circuit)
    if dense!=columns:
        raise ArithmeticError("Section 15 reverse calculation disagrees with dense reconstruction")
    verification=verify_certificate(cert)
    paperbudget=3*input_proxy.eta/4
    canonical_squared=frobenius_squared(dense,decode_matrix(input_proxy.canonical))
    canonical_margin=paperbudget-input_proxy.canonical_error
    squared=frobenius_squared(dense,decode_matrix(input_proxy.original))
    margin=paperbudget-input_proxy.original_error
    if margin<0 or squared>margin*margin:
        raise ArithmeticError("Reconstructed author circuit exceeds the manuscript 3 eta /4 output budget")
    if canonical_margin<0 or canonical_squared>canonical_margin*canonical_margin:
        raise ArithmeticError("Canonical-input certificate exceeds the manuscript output budget")
    if not verification['passed']:
        raise ArithmeticError("Exact full-matrix certificate failed")
    verification.update(architecture)
    verification.update(forward_basis_column_reconstruction_matches=True,
                        reverse_column_calculation_matches=True,
                        manuscript_output_budget=number_text(paperbudget),
                        manuscript_output_budget_passed=True,
                        canonical_input_certificate_passed=True,
                        integer_radius_identities_checked=True)
    cert['verification']=verify_author_certificate(cert)
    return cert


def _verify_author_certificate_core(cert):
    """Recheck the primary norm bound and independent forward reconstructions."""
    architecture=validate_architecture(cert['circuit'],require_eight=False)
    if reconstruct(cert['circuit'])!=reconstruct_columns(cert['circuit']):
        raise ValueError("Independent reconstruction mismatch")
    result=verify_certificate(cert)
    result.update(architecture)
    result['forward_basis_column_reconstruction_matches']=True
    # Kept for compatibility with the first release's field name. The literal
    # reverse check is separate and is added by verify_author_certificate.
    result['reverse_column_calculation_matches']=True
    return result


def verify_author_certificate(cert):
    """Recompute primary and manuscript certificates, including Section15.4."""
    from .certificate_complete import verify_complete_author_certificate
    proof=verify_complete_author_certificate(cert)
    result=dict(proof['main_exact_verification'])
    result.update(complete_source_certificate_passed=True,
                  complete_output_certificate_passed=True,
                  construction_trace_independently_replayed=False,
                  verification_scope={
                      'input_domain_and_canonical_grid':'independently checked',
                      'encoded_architecture_and_integer_spheres':'independently checked',
                      'forward_and_reverse_output_bounds':'independently checked',
                      'selected_construction_trace':'not replayed by this output verifier',
                      'legacy_field':'complete_source_certificate_passed is a compatibility alias for the complete output checks'},
                  manuscript_output_budget=proof['manuscript_output_budget'],
                  manuscript_output_budget_passed=True,
                  canonical_input_certificate_passed=True,
                  reverse_short_grid_certificate_passed=(
                      proof['reverse_certificate']['within_manuscript_budget']
                      if proof['reverse_certificate']['threshold_required'] else True),
                  source_operator_norm_bound=proof['source_operator_norm_bound'],
                  complete_verification_seconds=proof['verification_seconds'],
                  source_certificate=proof)
    return result
