"""Proof search on closed S bands, dyadic order d,S,h,k. Every cutoff retained."""
from common_low_independent import *
from time import monotonic
from fractions import Fraction as Q
from ordinary_common_square import fourth
def active(p,lo,hi):
    bits=p[1::4];a=int(bits or '0',2);m=1<<len(bits)
    return 32*(a+1)>lo*m and 32*a<hi*m
def roots(tag,lo,hi):
    if tag=='common':
        file=ROOT/'certificates/interior-transverse-regularity-v1.json'
        data=json.loads(file.read_text())[tag]
        accounting([dict(path=p) for p in data['low']],data['high'])
        assert not any(active(p,lo,hi) for p in data['high'])
        known={'E','P','R','penalty','gap1','gap2','swap','signal','negative'}
        todo=[p for p,v in data['low'].items() if active(p,lo,hi) and v not in known]
    else:
        file=ROOT_OUT/'coupled-mixed-20.json'
        data=json.loads(file.read_text());assert not data['frontier']
        accounting([dict(path=p) for p in data['rows']],[])
        todo=[p for p,v in data['rows'].items() if active(p,lo,hi) and not v.startswith('poly:')]
    return sorted(todo),hashlib.sha256(file.read_bytes()).hexdigest()
def search(tag,lo,hi,depth,limit,name):
    assert 0<lo<hi<=32 and tag in ('mixed','common')
    out=ROOT_OUT/f'singular-{tag}-{name}.json';assert not out.exists()
    with stage('prepare-exact-band',chart=tag,lo=lo,hi=hi):
        todo,sha=roots(tag,lo,hi)
        raw=global_tests(normalized('strong'),normalized(tag))
        ps={'E':raw['E'],'penalty':-raw['penalty'],'gap1':raw['gap1'],'gap2':raw['gap2']}
        deg=tuple(map(max,zip(*(p.degree_list() for p in ps.values()))))
        root={k:coefficients(p,[(0,1)]*4,degrees=deg) for k,p in ps.items()}
    @lru_cache(maxsize=72)
    def restrict(p):
        if not p:return root
        j=(1,0,2,3)[(len(p)-1)%4]
        return {k:halves(v,j)[int(p[-1])] for k,v in restrict(p[:-1]).items()}
    def reason(p):
        coords=box(p)
        if tag=='common' and coords[1][0]*8>=7*(1<<coords[1][1]):
            v=fourth(coords)
            if isinstance(v,str):
                if v=='bias':return ('time',)
            elif v<0:return ('quartic',)
        if tag=='common' and len(p)>32:return None
        t=restrict(p);ends=[(i,i+1,2**r) for i,r in coords]
        if positive(t['E'],ends) or positive(-t['E'],ends):return ('E',)
        for key in ('penalty','gap1','gap2'):
            a=t[key]
            if positive(a,ends) or (key=='penalty' and a.min()>=0):return (key,'0')
            ratio=sep(a,t['E'])
            if ratio is not None:return (key,ratio)
    n=0;rows={};pending=[];stack=[];done=0;last=monotonic()
    def save():
        counts=Counter(v[0] for v in rows.values())
        emit('band-progress',chart=tag,visited=n,roots_completed=done,total_roots=len(todo),excluded=len(rows),counts=dict(counts),deferred=len(pending),stack=len(stack))
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(tag=tag,lo=lo,hi=hi,roots=todo,done=done,rows=rows,pending=pending,stack=stack,depth=depth,counts=counts,parent=sha,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
    with stage('closed-band-cover',chart=tag,total_roots=len(todo),depth=depth,node_limit=limit):
        save()
        for prefix in todo:
            stack=[prefix]
            while stack and n<limit:
                p=stack.pop();n+=1;val=reason(p)
                if val:rows[p]=val
                elif len(p)>=depth:pending.append(p)
                else:stack.extend((p+'1',p+'0'))
                if n%500==0 or monotonic()-last>8:save();last=monotonic()
            if stack:break
            done+=1
        save()
        for prefix in todo[:done]:
            accounting([dict(path=p[len(prefix):]) for p in rows if p.startswith(prefix)],[p[len(prefix):] for p in pending if p.startswith(prefix)])
        print(json.dumps(dict(visited=n,roots=done,total=len(todo),deferred=len(pending),counts=Counter(v[0] for v in rows.values()))),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(sys.argv[1],*map(int,sys.argv[2:6]),sys.argv[6])
