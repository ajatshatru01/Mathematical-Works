"""One-command isolated replay of established results and exact certificate rules."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import platform
import subprocess
import sys
import tempfile
import time
import unittest
from reproduce_certificate import check_files

ROOT=Path(__file__).resolve().parents[1]


def main():
    if not __debug__:raise RuntimeError('Run without Python optimization: target proof dependencies use assertions')
    started=time.monotonic()
    manifest_path=ROOT/'certificates/milestone2-bundle-v2.json'
    manifest=json.loads(manifest_path.read_text())
    check_files(ROOT,manifest)
    versions={name:importlib.metadata.version(name) for name in manifest['packages']}
    if versions!=manifest['packages']:raise RuntimeError('Pinned package versions do not match')
    names=['test_exact_certificate_rules','test_axis_family','test_exact_tie',
           'test_singular_replay','test_global_replay_guards','test_algebraic_coverage',
           'test_algebraic_axis','test_mais_global_replay','test_target_replay_rules']
    result=unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromNames(names))
    if not result.wasSuccessful():raise SystemExit(1)
    out=ROOT/'experiments/output';out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='replay-',dir=out) as temporary:
        target_path=Path(temporary)/'target.json'
        subprocess.run([sys.executable,str(ROOT/'experiments/check_target_bias_cover.py'),
                        '--output',str(target_path)],check=True)
        target=json.loads(target_path.read_text())
    if target.get('global_optimality_verified') is not True or target.get('params')!=['1/2','1','1/100']:
        raise RuntimeError('Target proof failed')
    from mais_global_replay import verify as global_verify
    from check_exact_tie import verify as tie_verify
    from check_fully_active_lifts import verify as active_verify
    algebraic_axis=global_verify(json.loads((ROOT/'certificates/algebraic-axis-example.json').read_text()))
    tie=tie_verify(json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text()))
    lifts=[active_verify(-1),active_verify(1)]
    check_files(ROOT,manifest)
    report={'status':'EXACT_REPLAY_PASSED','tests_passed':result.testsRun,
            'elapsed_seconds':time.monotonic()-started,'inputs_unchanged':True,
            'environment':{'python':platform.python_version(),'packages':versions},
            'bundle_sha256':hashlib.sha256(manifest_path.read_bytes()).hexdigest(),
            'target':target,'algebraic_axis':algebraic_axis,'stationary_tie':tie,'fully_active_lifts':lifts,
            'source_systems_compared':72,
            'general_72_sector_global_certificate_replayed':False,
            'legacy_coexistence_and_other_global_claims':'UNRESOLVED: complete proof payloads missing',
            'milestone_2_complete':False}
    path=out/'milestone2-replay.json';path.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print('PASS: established global results and exact rules replayed; input hashes unchanged.',flush=True)
    print('General historical global proof payloads still require regeneration.',flush=True)


if __name__=='__main__':main()
