"""Check sparse diagonal membership and preserve remaining dyadic roots."""
from check_intermediate_joins import *
def result():
    cert=ROOT/'certificates'
    base=cert/'intermediate-frontier-v1.json'
    info=read(base)
    assert info==json.loads(json.dumps(run()))
    c=cert/'common-diagonal-16-v1.json'
    report=read(c)
    tree=ROOT_OUT/'physical-diag-a.json'
    assert report['input']==digest(tree) and report['source']==src('verify_physical_diagonal')
    proof=read(tree)
    assert proof['source']==src('physical_diagonal') and report['missing_and_reversal_rejected']
    assert not proof['pending'] and not proof['queue'] and report['leaves']==len(proof['rows'])
    roots=info['common']['pending']
    def check(p):assert len(p)==20 and int(p[1::4],2)>=30 and p[::4]=='11111'
    negative(lambda:check('0'+'1'*19))
    done=[p for p in roots if int(p[1::4],2)>=30]
    for p in done:check(p)
    todo=sorted(set(roots)-set(done))
    assert len(done)==3 and all(int(p[1::4],2)<30 for p in todo)
    emit('diagonal-join',closed=len(done),remaining=len(todo))
    return dict(source=digest(Path(__file__)),base=digest(base),diagonal=digest(c),common_sparse_from='15/16',closed=done,common=todo,mixed=info['mixed']['pending'],status='partial')
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    p=ROOT/'certificates/intermediate-frontier-v2.json'
    out=result()
    if p.exists():assert read(p)==out
    else:p.write_text(json.dumps(out,indent=2))
