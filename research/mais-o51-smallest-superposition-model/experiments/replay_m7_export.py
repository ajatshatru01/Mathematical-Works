"""Rebuild the research-only inputs and repeat selected or all M7 checks."""
import argparse,hashlib,json,shutil,sys,subprocess,os,re
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'solver'))
from progress_log import emit,stage

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def materialize(src,dest,files):
    dest.mkdir(parents=True,exist_ok=False)
    with stage('materialize',total=len(files)):
        for i,(name,h) in enumerate(files.items(),1):
            f=(src/name).resolve()
            g=(dest/name).resolve()
            assert f.is_relative_to(src) and g.is_relative_to(dest) and digest(f)==h,name
            g.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(f,g)
            assert digest(g)==h
            if i%100==0 or i==len(files):emit('copied',completed=i,total=len(files))
    (dest.parent/'snapshot.json').write_text(json.dumps(files,indent=2))

def run(home,files,jobs,workers):
    home=home.resolve()
    home.mkdir(parents=True,exist_ok=False)
    frozen=home/'export'
    materialize(root,frozen,files)
    logs=home/'logs'
    logs.mkdir()
    def work(key):
        assert re.fullmatch('[A-Za-z0-9_-]+',key)
        job=jobs[key]
        script='m7_case_worker.py' if job[0].endswith('.py') else 'm7_export_worker.py'
        cmd=[sys.executable,'-I','-B',str(frozen/'solver/run_instrumented.py'),'--log-dir',str(logs/key),'--interval','2','--',sys.executable,'-I','-B','-X','int_max_str_digits=0',str(frozen/'experiments'/script),json.dumps(job)]
        emit('job-start',task=key)
        status=subprocess.run(cmd,cwd=frozen,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'}).returncode
        if status or not (logs/key/'verified.json').is_file():return False
        receipt=json.loads((logs/key/'verified.json').read_text())
        return receipt['verified'] and receipt['job']==job
    results={}
    with stage('replay',total=len(jobs),workers=workers),ThreadPoolExecutor(workers) as pool:
        tasks={pool.submit(work,k):k for k in jobs}
        for future in as_completed(tasks):
            key=tasks[future]
            results[key]=future.result()
            emit('job-finished',task=key,passed=results[key],completed=len(results),total=len(jobs))
            (home/'results.json').write_text(json.dumps(results,indent=2))
    assert all(results.values()),[k for k,v in results.items() if not v]
    for name,h in files.items():assert digest(frozen/name)==h,name

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('destination',type=Path)
    a.add_argument('--workers',type=int,default=2)
    a.add_argument('--only',nargs='+')
    opt=a.parse_args()
    audit=json.loads((root/'certificates/milestone-7-export-audit-v1.json').read_text())
    selected=opt.only or list(audit['jobs'])
    assert len(set(selected))==len(selected)>0
    run(opt.destination,audit['files'],{k:audit['jobs'][k] for k in selected},opt.workers)
