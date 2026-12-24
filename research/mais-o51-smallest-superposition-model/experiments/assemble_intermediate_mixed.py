"""Flatten search output into a standalone mixed-band proof tree."""
from singular_band_search import *
from singular_tensor_band import bits
def merge(name):
    load=lambda n:json.loads((ROOT_OUT/(n+'.json')).read_text())
    source=name.rstrip('r')
    base=load('coupled-mixed-20');first=load('singular-mixed-'+source)
    panels=load('band-det-mixed-'+source);last=load('mixed-fast-'+source);tail=load('intermediate-'+name)
    assert not base['frontier'] and not first['stack'] and not last['queue'] and not tail['pending'] and not tail['queue'] and tail['state']['completed']==len(tail['roots'])
    lo,hi=first['lo'],first['hi']
    leaves={};outside=[]
    def add(p,v):
        assert p not in leaves;leaves[p]=v
    for p,r in base['rows'].items():
        if not active(p,lo,hi):outside.append(p)
        elif r.startswith('poly:'):
            key=r.split(':')[1].lstrip('-')
            add(p,[key] if key=='E' else [key,'0'])
    for p,v in first['rows'].items():add(p,v)
    for prefix,ids,sig in panels['rows']:
        for i in ids:
            p=first['pending'][i]
            assert all(v.startswith(u) for u,v in zip(prefix,bits(p)))
            add(p,['positive' if sig==1 else 'negative'])
    for p,v in last['rows'].items():add(p,v)
    for p,v in tail['rows'].items():add(p,['scalar',v])
    accounting([dict(path=p) for p in leaves],outside)
    output=ROOT_OUT/f'mixed-band-proof-{name}.json';assert not output.exists()
    output.write_text(json.dumps(dict(lo=lo,hi=hi,rows=leaves,outside=outside)))
    emit('assembled',leaves=len(leaves),outside=len(outside),counts=dict(Counter(v[0] for v in leaves.values())))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    with stage('assemble-mixed'):merge(sys.argv[1])
