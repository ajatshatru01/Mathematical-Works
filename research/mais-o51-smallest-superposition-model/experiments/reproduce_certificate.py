"""Replay a pinned certificate bundle; no harness files or generator imports needed."""
from pathlib import Path
import argparse
import hashlib
import importlib.metadata
import json
import platform
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]

def check_files(root,manifest):
    if manifest.get('schema')!='mais-certificate-bundle-v1':
        raise ValueError('Unsupported bundle schema')
    seen=set()
    for record in manifest['files']:
        name=record['path']; target=(root/name).resolve()
        if name in seen or Path(name).is_absolute() or '..' in Path(name).parts:
            raise ValueError('Duplicate or unsafe bundle path')
        if not target.is_relative_to(root.resolve()) or not target.is_file():
            raise ValueError(f'Missing/outside input: {name}')
        seen.add(name)
        actual=hashlib.sha256(target.read_bytes()).hexdigest()
        if actual!=record['sha256']:raise ValueError(f'Hash mismatch: {name}')
    if manifest['checker'] not in seen:raise ValueError('Checker is not pinned')
    return len(seen)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest',default='certificates/target-replay-bundle-v1.json')
    parser.add_argument('--integrity-only',action='store_true')
    args=parser.parse_args()
    if not __debug__:raise RuntimeError('Python optimization disables dependent proof assertions')
    manifest_path=(ROOT/args.manifest).resolve()
    if not manifest_path.is_relative_to(ROOT):raise ValueError('Manifest must be inside problem folder')
    manifest=json.loads(manifest_path.read_text(encoding='utf-8-sig'))
    count=check_files(ROOT,manifest)
    versions={name:importlib.metadata.version(name) for name in manifest['packages']}
    if versions!=manifest['packages']:raise ValueError(f'Environment differs from pinned bundle: {versions}')
    print(f'PASS: {count} input/source hashes; package versions match',flush=True)
    if args.integrity_only:return
    out=ROOT/'experiments'/'output';out.mkdir(exist_ok=True)
    report_path=out/'target-replay-result.json'
    # Remove any stale result from interpretation without deleting research history:
    # the checker must succeed before this newly written report is read.
    subprocess.run([sys.executable,str(ROOT/manifest['checker']),'--output',str(report_path)],check=True)
    report=json.loads(report_path.read_text(encoding='utf-8'))
    if report.get('global_optimality_verified') is not True or report.get('params')!=manifest['params']:
        raise ValueError('Replay did not establish the requested global result')
    check_files(ROOT,manifest)  # Certifies that replay did not alter frozen inputs.
    report['environment']={'python':platform.python_version(),'packages':versions}
    report['bundle_sha256']=hashlib.sha256(manifest_path.read_bytes()).hexdigest()
    report['inputs_unchanged']=True
    report_path.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print('PASS: complete replay; frozen inputs unchanged; report:',report_path)

if __name__=='__main__':main()
