"""Compile, decode or independently check a QIS66 packet. Supply p via epsilon."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter
from fractions import Fraction as F
from packet import pack, unpack, cost, require
from author_qis.integer_io import fraction_value as rat, number_text as txt, integer_value
from research_qis.certify import decode_matrix,encode_matrix

ROOT=Path(__file__).resolve().parent
VERSION="su8-qis66-v1"


def read(path):
    def unique(items):
        out=dict(items)
        require(len(out)==len(items),"repeated JSON field")
        return out
    return json.loads(Path(path).read_text(),parse_int=integer_value,object_pairs_hook=unique)


def precision(epsilon):
    eps=rat(epsilon)
    require(0<eps<1,"require 0 < epsilon < 1")
    return ((eps.denominator-1)//eps.numerator).bit_length()


def plan(epsilon,blocks,distinct):
    """Uniform per-use synthesis precision, cost before seeing any matrices.

    Optional pulse envelopes use the project's independent signed coupling
    model. The rational upper bound 355/113 avoids floating-point time budgets.
    """
    require(type(blocks) is int and type(distinct) is int and 1<=distinct<=blocks,
            "need 1 <= distinct <= blocks")
    eps=rat(epsilon)
    require(0<eps<1,"need 0 < program epsilon < 1")
    p=precision(eps/blocks)
    single=cost(p)
    pi_upper=F(355,113)
    with_phase=F(8,5)+F(9,10)+2*pi_upper
    literal=with_phase+pi_upper/4
    def time_grid(us):
        return (us.numerator*1000+us.denominator-1)//us.denominator
    return dict(blocks=blocks,distinct=distinct,program_tolerance=txt(eps),
                compile_epsilon=txt(F(1,1<<p)),
                synthesis_error_bound=txt(F(3*blocks,1<<(p+2))),
                per_distinct_block=single,oracle_queries=distinct,
                cache_bytes=distinct*single['payload_bytes'],
                max_logical_groups=17*blocks,max_interactions=8*blocks,
                max_edge_phases=22*blocks,
                model_independent_signed_edges=dict(
                    assumptions="1 rad/us per edge in parallel, 200 ns setup per A, "
                       "100 ns per parallel K, free Z frames, one drive per SU2, co-located",
                    scope="serial pulse execution only, excludes synthesis, transport, "
                       "calibration, controller latency and physical errors",
                    max_pulses=30*blocks,
                    global_phase_tracked_max_ns=time_grid(with_phase*blocks),
                    full_matrix_max_ns=time_grid(literal*blocks)))


def issue(word):
    stream=[]
    for j,layer in enumerate(word['local_layers']):
        if j:
            stream.append(dict(op="A",index=j,phases=word['interaction_layers'][j-1]))
        stream.append(dict(op="K",index=j,parallel_SU2=layer))
    return dict(order="chronological",phase_order=["12","13","23"],
                wires_MSB_first=[1,2,3],instructions=stream)


def validate(target,epsilon,radius):
    from author_qis.certificate_complete import validate_exact_su8
    p=precision(epsilon)
    require(0<=rat(radius)<=F(1,1<<(p+37)),"input radius exceeds the oracle budget")
    if not rat(radius):
        validate_exact_su8(target)
    else:
        decode_matrix(target)
    return p


def verify(blob,target,epsilon,radius=0):
    """Ignore any previous metadata and bind the decoded gates to this request."""
    from author_qis.certificate_complete import (_canonical_from_original,
            verify_complete_author_certificate)
    p=validate(target,epsilon,radius)
    word=unpack(blob,p)
    a,b,s=_canonical_from_original(target,p)
    cert=dict(schema='qis-a-rational-certificate-v1',target=target,tolerance=txt(rat(epsilon)),
              input_error=txt(rat(radius)),circuit=word,canonical_input=encode_matrix((a,b,s)),
              canonical_input_error=txt(F(140,s)))
    proof=verify_complete_author_certificate(cert)
    bound=rat(proof['source_operator_norm_bound'])
    require(proof['passed'] and bound<=F(3,1<<(p+2))<rat(epsilon),"budget failed")
    return dict(format=VERSION,passed=True,p=p,tolerance=cert['tolerance'],input_error=cert['input_error'],
                external_enclosure=bool(rat(radius)),A_count=len(word['interaction_layers']),
                payload_bytes=len(blob),bound=txt(bound),budget=txt(F(3,1<<(p+2))),
                proof=proof,issue=issue(word))


def quick_proposal(target,epsilon,p):
    """A single bounded proposal in an isolated process. No unverified output."""
    if p>32:
        return None
    re,im,d=decode_matrix(target)
    if max(abs(v).bit_length() for row in re+im+[[d]] for v in row)>256:
        return None
    with tempfile.TemporaryDirectory() as temp:
        src=Path(temp)/'input.json'
        dst=Path(temp)/'result.json'
        src.write_text(json.dumps(encode_matrix((re,im,d))))
        env=dict(os.environ,SU8_BITS='1024')
        proc=subprocess.run([sys.executable,'-B',str(ROOT/'proposal'/'su8_simplified.py'),
                str(src),'--no-short','--epsilon',txt(F(1,1<<p)),'-o',str(dst)],
                cwd=temp,env=env,timeout=4,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        return read(dst)['encoded'] if proc.returncode==0 else None


def compile_target(target,epsilon='1e-8',radius=0,*,accelerate=False,progress=None):
    """Strict default. The optional bounded proposal never replaces the exact branch on failure."""
    start=perf_counter()
    p=validate(target,epsilon,radius)
    proposal_status='off'
    if accelerate:
        from packet import local_packets
        for candidate in local_packets(target,p):
            try:
                info=verify(candidate,target,epsilon,radius)
                info.update(route='checked_tensor',elapsed_s=perf_counter()-start)
                return candidate,info
            except (ArithmeticError,ValueError):
                continue
    if accelerate and not rat(radius):
        proposal_status='unavailable_or_rejected'
        try:
            word=quick_proposal(target,epsilon,p)
            if word is not None:
                blob=pack(word,p)
                info=verify(blob,target,epsilon,radius)
                info.update(route='checked_proposal',elapsed_s=perf_counter()-start)
                return blob,info
        except (OSError,subprocess.SubprocessError,KeyError,TypeError,ValueError,ArithmeticError):
            pass
    os.environ.setdefault("AUTHOR_QIS_EXACT_ENGINE","calcium")
    from author_qis.exact_compiler import compile_target as exact
    result=exact(target,epsilon,rat(radius),progress=progress)
    blob=pack(result['certificate']['circuit'],p)
    info=verify(blob,target,epsilon,radius)
    ev=result['diagnostics']
    root=ev.get('right_root_witness',{})
    info.update(route='exact_cubic' if info['A_count'] else 'exact_scalar',
                proposal=proposal_status,elapsed_s=perf_counter()-start,
                selection=ev.get('selection',{}).get('counts',{}),
                right_degree=root.get('degree_at_most'),root_kind=root.get('kind'))
    return blob,info


def compile_oracle(oracle,epsilon='1e-8',**kwargs):
    p=precision(epsilon)
    reply=oracle(p+37)
    blob,info=compile_target(reply['target'],epsilon,reply['input_error'],**kwargs)
    info['request']=dict(query_bits=p+37,queries=1)
    return blob,info


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    sub=cli.add_subparsers(dest='cmd',required=True)
    pc=sub.add_parser('plan',help="uniform program budget for a sequence of SU(8) blocks")
    pc.add_argument('--epsilon',required=True,help="total synthesis error allowance")
    pc.add_argument('--blocks',required=True,type=int)
    pc.add_argument('--distinct',required=True,type=int)
    for cmd in ('cost','compile','verify','decode','repack','pulses'):
        c=sub.add_parser(cmd)
        c.add_argument('--epsilon',required=True)
        if cmd in ('compile','verify','repack','pulses'):
            c.add_argument('target',type=Path)
            c.add_argument('--input-error',default='0')
        if cmd in ('verify','decode','pulses'):
            c.add_argument('packet',type=Path)
        if cmd=='pulses':
            c.add_argument('--track-phase',action='store_true')
        if cmd=='repack':
            c.add_argument('previous',type=Path)
        if cmd in ('compile','repack'):
            c.add_argument('-o','--output',type=Path,required=True)
        if cmd=='compile':
            c.add_argument('--accelerate',action='store_true')
            c.add_argument('--progress',action='store_true')
    a=cli.parse_args()
    p=precision(a.epsilon)
    if a.cmd=='plan':
        info=plan(a.epsilon,a.blocks,a.distinct)
    elif a.cmd=='cost':
        info=cost(p)
    elif a.cmd=='decode':
        info=issue(unpack(a.packet.read_bytes(),p))
    else:
        target=read(a.target)
        if a.cmd=='verify':
            info=verify(a.packet.read_bytes(),target,a.epsilon,a.input_error)
        elif a.cmd=='pulses':
            from pulse_plan import fold
            blob=a.packet.read_bytes()
            checked=verify(blob,target,a.epsilon,a.input_error)
            word,schedule=fold(unpack(blob,p),tracked=a.track_phase)
            info=dict(bound=checked['bound'],p=p,external_enclosure=checked['external_enclosure'],
                      schedule=schedule,issue=issue(word))
        else:
            require(a.output.resolve()!=a.target.resolve(),"choose a separate packet file")
            if a.cmd=='compile':
                def notify(event,details):
                    if event in ('selection_started','selection_completed','left_preparation_started',
                                 'right_preparation_started','axis_polynomial_completed','center_started',
                                 'single_final_rounding_started','certified_success'):
                        print(event,file=sys.stderr,flush=True)
                blob,info=compile_target(target,a.epsilon,a.input_error,
                             accelerate=a.accelerate,progress=notify if a.progress else None)
            else:
                require(a.output.resolve()!=a.previous.resolve(),"choose a separate packet file")
                prev=read(a.previous)
                word=prev['encoded'] if 'encoded' in prev else prev.get('certificate',prev)['circuit']
                blob=pack(word,p)
                info=verify(blob,target,a.epsilon,a.input_error)
                info['route']='repacked_and_checked'
            a.output.write_bytes(blob)
    print(json.dumps(info,indent=2,allow_nan=False))


if __name__=='__main__':
    main()
