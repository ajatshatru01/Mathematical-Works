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
    with stage('load-export',module=mod):
        obj=importlib.import_module(mod)
        path=Path(obj.__file__).resolve()
        assert path.is_relative_to(root)
    with stage('recompute',module=mod,entry=func,arguments=args):
        if func=='transverse':
            result={'above':{tag:obj.high(tag) for tag in ('strong','mixed','common')}}
            first=obj.normalized('strong')
            for tag in ('mixed','common'):result[tag]=obj.verify_tree(tag,first,obj.normalized(tag))
        else:
            kw={'save':False} if func=='replay' and mod in ('audit_common_stream','audit_hybrid_common','audit_intermediate_leaves') else {}
            result=getattr(obj,func)(*args,**kw)
    with stage('compare-frozen-evidence',module=mod):
        raw=json.dumps(result,default=str,ensure_ascii=True)
        (folder/'recomputed.json').write_text(raw)
        actual=json.loads(raw)
        if reference:
            p=(root/reference).resolve();assert p.is_relative_to(root)
            expected=json.loads(p.read_text(encoding='utf-8'))
            if func=='transverse':expected={k:expected[k] for k in ('above','mixed','common')}
            if expected!=actual:
                diff=[k for k in (set(expected)|set(actual)) if expected.get(k)!=actual.get(k)] if isinstance(actual,dict) and isinstance(expected,dict) else ['value']
                raise AssertionError(('frozen mismatch',reference,diff))
        imports=[]
        for m in list(sys.modules.values()):
            f=getattr(m,'__file__',None)
            if f and Path(f).is_file():
                f=Path(f).resolve()
                if f.is_relative_to(root):imports.append(f.relative_to(root).as_posix())
                elif f!=Path(__file__).resolve() and not any(f.is_relative_to(Path(k).resolve()) for k in (sys.prefix,sys.base_prefix)):
                    raise RuntimeError(('external import',str(f)))
        record=dict(job=job,source=sha(path),reference=sha(p) if reference else None,imports=sorted(set(imports)),python=platform.python_version(),pid=os.getpid(),cpu=time.process_time(),verified=True)
        (folder/'verified.json').write_text(json.dumps(record,indent=2))
        emit('verified',module=mod,completed=1,total=1)
        print(json.dumps(dict(module=mod,matched=reference,imports=len(imports))),flush=True)
if __name__=='__main__':execute(json.loads(sys.argv[1]))
