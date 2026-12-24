"""Join the middle mixed and high common physical certificates by rational endpoints."""
from check_intermediate_joins import *
from check_extended_join import run as previous
def run():
    cert=ROOT/'certificates';base=cert/'intermediate-frontier-v3.json'
    data=read(base);assert data==previous()
    out=dict(base=digest(base),source=digest(Path(__file__)),status='partial',reports={})
    for tag,name,domain in [('mixed','m4a',[True,4,30,1]),('common','c29a',[False,29,32,4])]:
        f=cert/f'contract-{name}-v1.json';report=read(f)
        out['reports'][name]=digest(f)
        tree=ROOT_OUT/f'contract-{name}.json'
        t=read(tree)
        assert report['source']==src('audit_physical_contraction') and report['input']==digest(tree)
        assert t['source']==src('contract_physical') and t['domain']==domain==report['domain']
        assert not t['queue'] and not t['pending'] and report['missing_and_reversal_rejected']
        assert report['leaves']==len(t['rows'])
        _,lo,hi,top=domain
        def validate(todo,bottom):
            assert bottom==32-top
            assert sorted(todo)==sorted(p for p in data[tag] if int(p[1::4],2)<bottom)
            assert all(lo<=int(p[0::4],2)<hi for p in data[tag] if int(p[1::4],2)>=bottom)
        todo=[p for p in data[tag] if int(p[1::4],2)<32-top]
        validate(todo,32-top)
        negative(lambda:validate(todo,31-top))
        negative(lambda:validate(todo[1:],32-top))
        out[tag]=todo
        emit('physical-join',chart=tag,remaining=len(todo),closed=len(data[tag])-len(todo))
        print(tag,len(todo),Counter(int(p[1::4],2) for p in todo))
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    f=ROOT/'certificates/intermediate-frontier-v4.json'
    out=run()
    if f.exists():assert read(f)==out
    else:f.write_text(json.dumps(out,indent=2))
