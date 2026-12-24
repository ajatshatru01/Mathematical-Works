"""Verify the five audited middle strips complete the strict mixed chamber."""
from check_intermediate_joins import *
from check_contracted_join import run as previous
def run():
    cert=ROOT/'certificates';base=cert/'intermediate-frontier-v4.json'
    data=read(base);assert data==previous()
    out=dict(base=digest(base),source=digest(Path(__file__)),common=data['common'],mixed=[],reports={},status='strict mixed complete, strict common partial')
    panels=[];total=0
    for name in ('mix48','mix816','mix1624','mix2428','mix2830'):
        path=cert/f'strip-physical-{name}-v1.json';r=read(path)
        file=ROOT_OUT/f'strip-physical-{name}.json';t=read(file)
        assert r['mixed'] is t['mixed'] is True and r['domain']==t['domain']
        assert r['input']==digest(file) and r['leaves']==len(t['rows'])
        assert not t['pending'] and not t['queue'] and r['missing_and_reversal_rejected']
        assert r['core']==src('contract_physical') and r['source']==src('audit_physical_strip')
        assert t['source']==src('physical_strip')
        panels.append(r['domain']);total+=r['leaves'];out['reports'][name]=digest(path)
        emit('checked-panel',name=name,leaves=r['leaves'],completed=len(panels),total=5)
    def validate(ps):
        endpoint=4
        for a,b,c,d in ps:
            assert (a,b)==(1,5) and c==endpoint<d
            endpoint=d
        assert endpoint==30
        for p in data['mixed']:
            j=int(p[1::4],2);i=int(p[::4],2)
            assert any(a<=31-j and 32-j<=b and c<=i<d for a,b,c,d in ps)
    validate(panels)
    negative(lambda:validate(panels[:2]+panels[3:]))
    negative(lambda:validate([[2,5,4,8]]+panels[1:]))
    negative(lambda:validate([[1,5,4,7]]+panels[1:]))
    out.update(leaves=total,covered=len(data['mixed']),bounds=panels)
    print('mixed',len(data['mixed']),'covered with',total,'leaves. common pending',len(out['common']))
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    path=ROOT/'certificates/intermediate-frontier-v5.json'
    result=run()
    if path.exists():assert read(path)==result
    else:path.write_text(json.dumps(result,indent=2))
