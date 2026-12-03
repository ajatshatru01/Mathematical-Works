"""Replay the supplementary Milestone 2 rules bundle; not a full global solver."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import platform
import unittest
from reproduce_certificate import check_files

ROOT=Path(__file__).resolve().parents[1]


def main():
    path=ROOT/'certificates/certificate-rules-bundle-v1.json'
    manifest=json.loads(path.read_text())
    check_files(ROOT,manifest)
    versions={name:importlib.metadata.version(name) for name in manifest['packages']}
    if versions!=manifest['packages']:raise RuntimeError('Package version mismatch')
    names=['test_exact_certificate_rules','test_axis_family','test_exact_tie',
           'test_singular_replay','test_global_replay_guards']
    suite=unittest.defaultTestLoader.loadTestsFromNames(names)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():raise SystemExit(1)
    from check_axis_family import verify as axis_verify
    from check_exact_tie import verify as tie_verify
    axis=axis_verify(json.loads((ROOT/'certificates/axis-family-example.json').read_text()))
    tie=tie_verify(json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text()))
    check_files(ROOT,manifest)
    report={'status':'RULE_REPLAY_PASSED','tests_passed':result.testsRun,
            'environment':{'python':platform.python_version(),'packages':versions},
            'bundle_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
            'inputs_unchanged':True,'axis_family_example':axis,'stationary_tie':tie,
            'milestone_2_complete':False,
            'remaining':'Exhaustive real coverage and certified lifts for interfaces and singular components'}
    out=ROOT/'experiments/output';out.mkdir(exist_ok=True)
    (out/'certificate-rules-report.json').write_text(json.dumps(report,indent=2)+'\n')
    print('PASS:',result.testsRun,'tests; pinned inputs unchanged. Milestone 2 remains open.')


if __name__=='__main__':main()
