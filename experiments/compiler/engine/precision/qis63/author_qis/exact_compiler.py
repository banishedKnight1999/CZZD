"""Manuscript compiler using selected exact algebraic arithmetic throughout.

The input oracle is queried once, at p+37 bits. Sections 11--14 then operate
on its stored rational reply with exact rational/interval/algebraic arithmetic.
There is one final sphere-chart rounding, after local fusion (Section 15).
Every returned circuit passes the independent integer operator-norm certificate.

This module has no precision-escalation limit, numerical branch tolerance,
optimization solver, or alternative circuit-synthesis fallback. Exceptions are
invalid inputs, resource/runtime failures, or failed implementation invariants;
they are never represented as counterexamples to the manuscript theorem.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from .integer_io import number_text, integer_text, integer_value, fraction_text, fraction_value
import json
from pathlib import Path
import sys
from time import perf_counter

from .exact_scalar import Real, Complex, backend_info,is_deferred
from .exact_matrix import Matrix, eye
from .exact_algebra import I2, as_matrix, block_diag, kron
from .exact_invariants import require_matrix_equal
from .input_proxy import make_proxy, precision_request
from .exact_ir import local, lower_word, native_matrix, encode_native, word_matrix, decode_exact_matrix
from .certification import certify_author
from .exact_left_recovery import prepare_left, finish_left
from .exact_right_recovery import prepare_right, finish_right
from .exact_center_recovery import recover_center, balanced_center

COMPILER_ID='su8-strict-cubic-v1'


def json_diagnostics(value):
    """Save selected roots, rational bounds and branch evidence without floats.

    Wall-clock times are ordinary diagnostic floats; they never participate in
    a construction decision. Matrices are omitted from diagnostic dictionaries
    because the executable gate encoding and final certificate carry the result.
    """
    if isinstance(value,dict):
        return {number_text(k):json_diagnostics(v) for k,v in value.items() if not isinstance(v,Matrix)}
    if isinstance(value,(list,tuple)):
        return [json_diagnostics(v) if not isinstance(v,Matrix)
                else {'omitted_exact_matrix_shape':[v.rows,v.cols]} for v in value]
    if isinstance(value,(str,bool,int,float)) or value is None:return value
    if isinstance(value,Fraction):return number_text(value)
    if isinstance(value,(Real,Complex)):
        if is_deferred(value):return value.exact_data()
        if value.imag==0:
            try:return number_text(value.real.as_fraction())
            except ValueError:pass
        return value.exact_data()
    raise TypeError(f'Unsupported exact compiler diagnostic: {type(value).__name__}')


def _notify(progress,event,**data):
    if progress is not None:progress(event,data)


def assemble_selected_csd(selected,epsilon,p=None,*,progress=None,verify_identities=False):
    """Execute the shared dependency graph; chronological order is R(3),M(2),L(3).

    ``verify_identities`` additionally reconstructs dense exact matrices for
    debugging. Its value cannot change a selected branch, root, or output gate.
    The independent integer output certificate is mandatory in either mode.
    """
    epsilon,p0,eta=precision_request(epsilon)
    if p is not None and p!=p0:raise ValueError('p must be the manuscript tolerance precision')
    p=p0;alpha=eta/16
    Q=selected['Q'];phases=selected['phases'];circles=selected['circles']
    stages={}
    _notify(progress,'left_preparation_started');t=perf_counter()
    left_relative=selected.get('left_relative')
    if left_relative is None and selected.get('exact_left_relative') is not None:
        # Q1 Q0† = u0 conjugate(u1) A1 A0†, retaining both linked phases.
        left_relative=selected['exact_left_relative']*(phases[0]*phases[1].conjugate())
    left_prepared=prepare_left(Q[0],Q[1],alpha=alpha,kak_data=selected.get('left_kak'),
        initial_relative=left_relative,verify_identities=verify_identities,progress=progress)
    stages['left_preparation_seconds']=perf_counter()-t
    _notify(progress,'right_preparation_started',elapsed_seconds=stages['left_preparation_seconds']);t=perf_counter()
    right_prepared=prepare_right(Q[2],Q[3],left_prepared['zV'],epsilon=epsilon,p=p,
                                  initial_relative=selected.get('right_relative'),
                                  initial_kak_factorization=selected.get('right_kak_factorization'),
                                  verify_identities=verify_identities,progress=progress)
    stages['right_preparation_seconds']=perf_counter()-t
    _notify(progress,'left_finalization_started',elapsed_seconds=stages['right_preparation_seconds']);t=perf_counter()
    left=finish_left(left_prepared,right_prepared['m_R'],verify_identities=verify_identities,
                     progress=progress)
    stages['left_finalization_seconds']=perf_counter()-t
    _notify(progress,'right_finalization_started',elapsed_seconds=stages['left_finalization_seconds']);t=perf_counter()
    right=finish_right(right_prepared,left['n_L'],verify_identities=verify_identities,progress=progress)
    stages['right_finalization_seconds']=perf_counter()-t
    _notify(progress,'center_started',elapsed_seconds=stages['right_finalization_seconds']);t=perf_counter()
    center=recover_center(circles,left['n_L'],left['m_L'],left['zL'],
                          right['n_R'],right['m_R'],right['zE'],scalar_phases=phases,verify_identities=verify_identities)
    stages['center_seconds']=perf_counter()-t
    ux=as_matrix(selected.get('ux',I2));uy=as_matrix(selected.get('uy',I2))
    word=([local(uy)]+left['word_matrix_order']+center['word_matrix_order']
          +right['word_matrix_order']+[local(ux.H)])
    native=lower_word(word)
    if len(native['interaction_layers'])!=8:
        raise ArithmeticError('The non-scalar manuscript recovery must have eight A slots')
    constructed=adjusted=None
    if verify_identities:
        _notify(progress,'dense_exact_identity_verification_started')
        constructed=native_matrix(native)
        u0,u1,v0,v1=phases
        adjusted=(kron(uy,eye(4))*block_diag(u0*left['Q0'],u1*left['Q1'])
                  *balanced_center(circles)*block_diag(v0*right['Q2'],v1*right['Q3'])
                  *kron(ux.H,eye(4)))
        require_matrix_equal(constructed,adjusted,'shared-data exact recovery')
        require_matrix_equal(constructed,word_matrix(word),'exact source-word lowering')
    diagnostics={
      'dependency_order':['left support and V','right polynomial and m_R','left E_L and n_L',
                          'right E_R and n_R','shared signed-Euler center'],
      'execution_order':['right_3','center_2','left_3'],
      'source_sections':['7','8-9','7','9','10'],
      'left_preparation':left_prepared['diagnostics'],
      'left_relative_evaluation':left_prepared['initial_relative_evaluation'],
      'left_finalization':left['diagnostics'],
      'right':right['diagnostics'],'center':center['diagnostics'],
      'right_exact_identities':right.get('exact_identities'),
      'right_root_witness':right['root_witness'],
      'left_repair':left_prepared['repair'],
      'left_circle_regularizations':left_prepared['circle_regularizations'],
      'right_regularization':right_prepared['regularization'],
      'dense_exact_identity_verification':('passed' if verify_identities else 'not_requested'),
      'stage_seconds':stages,
      'recovery_arithmetic':'selected exact algebraic scalars; exact zeros, signs and ordered roots'}
    return {'native':native,'word_matrix_order':word,'matrix':constructed,
            'adjusted_matrix':adjusted,'diagnostics':diagnostics,
            'left':left,'right':right,'center':center}


def compile_target(target_exact,epsilon='1e-8',input_error=0,*,progress=None,
                   verify_identities=False):
    """Compile a legal rational target/oracle enclosure using the source algorithm.

    A nonzero ``input_error`` is the caller's justified operator-norm enclosure
    of an ideal SU(8) target. It must be at most 2^(-p-37). With zero enclosure,
    exact SU(8) membership is checked before construction. No output is returned
    unless the mandatory independent rational verifier accepts it.
    """
    started=perf_counter();epsilon,p,eta=precision_request(epsilon)
    input_error=fraction_value(input_error)
    _notify(progress,'input_proxy_started',p=p,oracle_query_bits=p+37)
    if not input_error:
        from .certificate_complete import validate_exact_su8
        validate_exact_su8(target_exact)
    proxy=make_proxy(target_exact,epsilon,input_error)
    proxy_seconds=perf_counter()-started
    evidence={'source_theorem':'1.3','compiler_id':COMPILER_ID,'exact_backend':backend_info(),
              'proxy_seconds':proxy_seconds,'working_precision_attempts':0,
              'numerical_zero_threshold':None,'input_query_bits':p+37}
    if proxy.scalar_exit is not None:
        native={'local_layers':[[proxy.scalar_exit*I2,I2,I2]],'interaction_layers':[]}
        evidence.update(source_scalar_exit='Section11.2',scalar_exit=proxy.scalar_exit)
    else:
        from .exact_selection import select_compatible_csd
        _notify(progress,'selection_started');t=perf_counter()
        selected=select_compatible_csd(decode_exact_matrix(proxy.proxy),epsilon=epsilon,
                    progress=progress,verify_adjustment=verify_identities)
        evidence['selection_seconds']=perf_counter()-t
        _notify(progress,'selection_completed',seconds=evidence['selection_seconds'])
        assembled=assemble_selected_csd(selected,epsilon,p=p,progress=progress,
                                       verify_identities=verify_identities)
        native=assembled['native']
        evidence.update(assembled['diagnostics'])
        evidence['selection']=selected['evidence']
    _notify(progress,'single_final_rounding_started');t=perf_counter()
    encoded,rounding=encode_native(native,p,with_evidence=True)
    evidence['rounding']=rounding
    from .exact_ir import SPECTATOR_GAUGES
    evidence['matrix_order_spectator_Z_frames']=list(SPECTATOR_GAUGES) if len(encoded['interaction_layers'])==8 else []
    evidence['rounding_seconds']=perf_counter()-t
    _notify(progress,'independent_integer_certification_started');t=perf_counter()
    evidence=json_diagnostics(evidence)
    cert=certify_author(encoded,proxy,evidence)
    cert['compiler']=COMPILER_ID
    evidence['independent_certification_seconds']=perf_counter()-t
    evidence['all_output_factors_exactly_unitary']=True
    _notify(progress,'certified_success',interaction_count=len(encoded['interaction_layers']),
            compile_seconds=perf_counter()-started)
    return {'status':'certified_success','compiler':COMPILER_ID,
            'certificate':cert,'compile_seconds':perf_counter()-started,
            'diagnostics':evidence,'history':[]}


def compile_oracle(target_oracle,epsilon='1e-8',**options):
    """One target query at the precise manuscript request, independent of recovery."""
    epsilon,p,_=precision_request(epsilon)
    reply=target_oracle(p+37)
    result=compile_target(reply['target'],epsilon,fraction_value(reply['input_error']),**options)
    result['oracle_query']={'requested_bits':p+37,'query_count':1,
                            'provenance':reply.get('provenance')}
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=Path)
    parser.add_argument('--epsilon',default='1e-8')
    parser.add_argument('--input-error',default='0')
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--verify-identities',action='store_true')
    parser.add_argument('--progress',action='store_true')
    args=parser.parse_args()
    def progress(event,data):print(json.dumps({'event':event,**json_diagnostics(data)}),file=sys.stderr,flush=True)
    result=compile_target(json.loads(args.target.read_text()),args.epsilon,fraction_value(args.input_error),
               progress=progress if args.progress else None,verify_identities=args.verify_identities)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'compiler':result['compiler'],
                      'compile_seconds':result['compile_seconds'],
                      'verification':result['certificate']['verification']},indent=2))


if __name__=='__main__':main()
