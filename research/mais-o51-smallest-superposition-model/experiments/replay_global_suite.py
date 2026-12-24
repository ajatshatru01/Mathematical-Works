"""Replay all five regenerated fixed-parameter global proofs and exact rules.

Requires the frozen suite manifest. Does not run discovery or import a harness.
"""
from pathlib import Path
import hashlib,json,subprocess,sys,time
from reproduce_certificate import check_files

ROOT=Path(__file__).resolve().parents[1]
CASES=[
    ('replay_milestone2.py','milestone2-replay.json',['1/2','1','1/100'],2),
    ('reproduce_asymmetric.py','asymmetric-fifth-replay.json',['1/5','1','1/200'],4),
    ('reproduce_third.py','third-3987-replay.json',['1/3','1','3987/1000000'],4),
    ('reproduce_unequal.py','unequal-four-fifths-replay.json',['4/5','5','1/100'],2),
    ('reproduce_coexistence.py','coexistence-three-fifths-replay.json',['3/5','1','exact-tie-three-fifths'],6),
]


def main():
    if not __debug__:raise RuntimeError('Run without Python optimization')
    started=time.monotonic()
    path=ROOT/'certificates/global-suite-bundle-v1.json'
    manifest=json.loads(path.read_text())
    check_files(ROOT,manifest)
    results=[]
    for script,filename,parameters,number in CASES:
        subprocess.run([sys.executable,str(ROOT/'experiments'/script)],check=True)
        report_path=ROOT/'experiments/output'/filename
        report=json.loads(report_path.read_text())
        actual=report['target'] if script=='replay_milestone2.py' else report
        if actual.get('global_optimality_verified') is not True or actual.get('params')!=parameters:
            raise ValueError('Global scope mismatch: '+script)
        if actual.get('weight_configurations')!=number:
            raise ValueError('Wrong minimizer count: '+script)
        if report.get('inputs_unchanged') is not True:
            raise ValueError('Missing unchanged-input verification')
        results.append({'params':parameters,'weight_configurations':number,
                        'global_optimality_verified':True,'counts':actual['counts'],
                        'report':filename,'report_sha256':hashlib.sha256(report_path.read_bytes()).hexdigest()})
    check_files(ROOT,manifest)
    summary={'status':'EXACT_REPLAY_PASSED','five_fixed_global_certificates_verified':True,
             'inputs_unchanged':True,'results':results,'elapsed_seconds':time.monotonic()-started,
             'bundle_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
             'full_phase_diagram_verified':False,
             'general_certificate_generation_complete':False,
             'scope':'Five fixed-parameter global reports; exact axis families and supporting algebraic rules. No uniform phase-diagram claim.'}
    (ROOT/'experiments/output/global-suite-replay.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('PASS: five complete global proofs and exact rules replayed; pinned inputs unchanged.')


if __name__=='__main__':main()
