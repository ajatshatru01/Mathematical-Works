"""Reconcile the expanded small-ratio proofs and the upper mixed diagonal."""
from check_diagonal_join import result,ROOT,ROOT_OUT,src,read,digest,negative,emit,Counter,json,Path
def run():
    cert=ROOT/'certificates';base=cert/'intermediate-frontier-v2.json'
    data=read(base);assert data==result()
    hashes={base.name:digest(base)}
    def lookup(name,tree,checker,script):
        f=cert/(name+'.json');r=read(f);hashes[f.name]=digest(f)
        p=ROOT_OUT/(tree+'.json');d=read(p)
        assert not d['queue'] and not d['pending']
        assert digest(p)==r['input'] and d['source']==src(script)
        assert len(d['rows'])==r['leaves']
        if checker:assert r['source']==src(checker) and r['missing_and_wrong_sign_rejected']
        return r
    lookup('common-extended-v1','common-extended-b','verify_common_extended','common_extended_axis')
    for n in [0,1]:
        z=lookup(f'mixed-normalized-norm{n}-v1',f'mixed-corner-norm{n}','verify_normalized_axis','mixed_normalized_axis')
        assert z['large']==bool(n)
    panel=lookup('sparse-panel-mp30b-v1','physical-mp30b',None,'physical_diagonal')
    assert panel['bounds']==[30,32,5] and not panel['unverified'] and panel['missing_and_reversal_rejected']
    for key,val in panel['sources'].items():assert src(key)==val
    out=dict(inputs=hashes,source=digest(Path(__file__)),status='partial')
    for tag in ('common','mixed'):
        def keep(p):
            assert len(p)==20 and int(p[1::4],2)>=(14 if tag=='common' else 27)
            i=int(p[::4],2)
            return i>=4 and (tag=='common' or i<30)
        roots=data[tag]
        def validate(ps):assert ps==sorted(p for p in roots if keep(p))
        todo=sorted(filter(keep,roots));validate(todo)
        negative(lambda:validate(todo[1:]))
        negative(lambda:validate(sorted(todo+[next(p for p in roots if not keep(p))])))
        out[tag]=todo
        emit('extended-coverage',chart=tag,closed=len(roots)-len(todo),remaining=len(todo))
        print(tag,len(todo),Counter(int(p[1::4],2) for p in todo))
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    p=ROOT/'certificates/intermediate-frontier-v3.json'
    res=run()
    if p.exists():assert read(p)==res
    else:p.write_text(json.dumps(res,indent=2))
