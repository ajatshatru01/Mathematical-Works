"""Run one frozen research-export test in an isolated Python process, assertions enabled."""
import sys,os,json,hashlib,importlib,time,platform
from pathlib import Path
if not __debug__ or not sys.flags.isolated:raise RuntimeError("Use python -I -B")
root=Path.cwd().resolve()
assert (root/'PROBLEM.md').is_file()
exp=root/'experiments'
sys.path[:0]=[str(exp),str(root/'solver'),str(root)]
from progress_log import stage,emit
folder=Path(os.environ['MAIS_PROGRESS_LOG']).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def execute(job):
    mod,func,args,reference=job
    import runpy,shutil
    argv=[s.replace('@OUT',str(folder/'raw.json')).replace('@CP',str(folder/'checkpoint.json')) for s in args]
    sys.argv=[mod]+argv
    if func=='fresh':
        work=folder/'work';work.mkdir()
        paths=json.loads((root.parent/'snapshot.json').read_text())
        with stage('isolate-report',total=len(paths)):
            for i,(rel,dig) in enumerate(paths.items(),1):
                if rel==reference:continue
                dest=work/rel;dest.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(root/rel,dest)
                assert sha(dest)==dig
                if i%150==0:emit('staged',completed=i,total=len(paths))
        sys.path[:3]=[str(work/'experiments'),str(work/'solver'),str(work)]
        os.chdir(work)
    else:work=root
    with stage('load-export',module=mod):
        path=work/mod
        assert path.resolve().is_relative_to(work) and path.is_file()
    with stage('recompute',module=mod,entry=func,arguments=args):
        runpy.run_path(str(path),run_name='__main__')
        if func=='fresh':result=json.loads((work/reference).read_text())
        elif func=='no-output':result=dict(passed=True)
        else:result=json.loads((folder/'raw.json').read_text())
    with stage('compare-frozen-evidence',module=mod):
        raw=json.dumps(result,default=str,ensure_ascii=True)
        (folder/'recomputed.json').write_text(raw)
        actual=json.loads(raw)
        if reference:
            p=(root/reference).resolve();assert p.is_relative_to(root)
            expected=json.loads(p.read_text(encoding='utf-8'))
            if func.startswith('fixed'):
                expected=expected['results'][int(func[-1])]
                keys=['params','weight_configurations','global_optimality_verified','counts']
                assert actual['status']=='EXACT_COMPUTATIONAL_CERTIFICATE'
                expected={k:expected[k] for k in keys};actual={k:actual[k] for k in keys}
            elif func=='half':
                for v in [actual,expected]:
                    for section in [v]+[v[k] for k in ('large','middle','small','crossover')]:
                        assert section.pop('elapsed_seconds')>=0
            if expected!=actual:
                diff=[k for k in (set(expected)|set(actual)) if expected.get(k)!=actual.get(k)] if isinstance(actual,dict) and isinstance(expected,dict) else ['value']
                raise AssertionError(('frozen mismatch',reference,diff))
        imports=[]
        for m in list(sys.modules.values()):
            f=getattr(m,'__file__',None)
            if f and Path(f).is_file():
                f=Path(f).resolve()
                if f.is_relative_to(work):imports.append(f.relative_to(work).as_posix())
                elif f==root/"solver/progress_log.py":continue
                elif f!=Path(__file__).resolve() and not any(f.is_relative_to(Path(k).resolve()) for k in (sys.prefix,sys.base_prefix)):
                    raise RuntimeError(('external import',str(f)))
        record=dict(job=job,source=sha(path),reference=sha(p) if reference else None,imports=sorted(set(imports)),python=platform.python_version(),pid=os.getpid(),cpu=time.process_time(),verified=True)
        (folder/'verified.json').write_text(json.dumps(record,indent=2))
        emit('verified',module=mod,completed=1,total=1)
        print(json.dumps(dict(module=mod,matched=reference,imports=len(imports))),flush=True)
if __name__=='__main__':execute(json.loads(sys.argv[1]))
