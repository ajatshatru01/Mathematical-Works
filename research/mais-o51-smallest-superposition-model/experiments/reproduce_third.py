"""Standalone, read-only replay of the third case global certificate."""
from pathlib import Path
import hashlib
import importlib.metadata
import json
import platform
import subprocess
import sys
import tempfile
import time
from reproduce_certificate import check_files

ROOT=Path(__file__).resolve().parents[1]


def main():
    if not __debug__:raise RuntimeError('Run without Python optimization')
    started=time.monotonic()
    path=ROOT/'certificates/third-3987-bundle-v1.json'
    manifest=json.loads(path.read_text())
    check_files(ROOT,manifest)
    versions={name:importlib.metadata.version(name) for name in manifest['packages']}
    if versions!=manifest['packages']:raise ValueError('Pinned environment mismatch')
    for script in ('verify_third_kernel.py','test_third_root_box.py','test_third_cover.py'):
        subprocess.run([sys.executable,str(ROOT/'experiments'/script)],check=True)
    out=ROOT/'experiments/output';out.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='third-replay-',dir=out) as temporary:
        report_path=Path(temporary)/'report.json'
        subprocess.run([sys.executable,str(ROOT/'experiments/check_third_cover.py'),
                        '--output',str(report_path)],check=True)
        report=json.loads(report_path.read_text())
    if report.get('global_optimality_verified') is not True or report.get('params')!=['1/3','1','3987/1000000']:
        raise ValueError('Global replay failed')
    check_files(ROOT,manifest)
    report.update(environment={'python':platform.python_version(),'packages':versions},
                  bundle_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                  inputs_unchanged=True,total_replay_seconds=time.monotonic()-started)
    (out/'third-3987-replay.json').write_text(json.dumps(report,indent=2)+'\n')
    print('PASS: third-case global proof replayed; all pinned inputs unchanged.')


if __name__=='__main__':main()
