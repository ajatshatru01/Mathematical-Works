"""Independent low-S search. Only Bernstein inequality witnesses and fourth variation."""
from ordinary_common_square import fourth,ROOT,ROOT_OUT,stage,emit,hashlib,os,sys,json
from mixed_joint_strip import normalized,global_tests,coefficients,halves,positive,accounting,sep
from collections import Counter
from functools import lru_cache
from pathlib import Path
def parent():
    src=ROOT/'certificates/interior-transverse-regularity-v1.json'
    record=json.loads(src.read_text())['common']
    accounting([dict(path=p) for p in record['low']],record['high'])
    def low(p):return 32*int(p[1::4] or '0',2)<2**len(p[1::4])
    assert not any(map(low,record['high']))
    known={'E','P','R','penalty','gap1','gap2','swap','signal','negative'}
    todo={p for p,v in record['low'].items() if low(p) and v not in known}
    assert len(todo)==76 and all(len(p)==20 and int(p[1::4],2)==0 for p in todo)
    return todo,hashlib.sha256(src.read_bytes()).hexdigest()
def box(p):
    return tuple((int(p[i::4],2),len(p[i::4])) for i in (1,0,2,3))
def run(limit):
    with stage('common-physical-gaps'):
        todo,sha=parent()
        raw=global_tests(normalized('strong'),normalized('common'))
        ps={'E':raw['E'],'penalty':-raw['penalty'],'gap1':raw['gap1'],'gap2':raw['gap2']}
        deg=tuple(map(max,zip(*(p.degree_list() for p in ps.values()))))
        root={k:coefficients(p,[(0,1)]*4,degrees=deg) for k,p in ps.items()}
    @lru_cache(maxsize=50)
    def restrict(p):
        if not p:return root
        j=(1,0,2,3)[(len(p)-1)%4]
        return {k:halves(v,j)[int(p[-1])] for k,v in restrict(p[:-1]).items()}
    def reason(p):
        coords=box(p)
        if coords[1][0]*8>=7*(1<<coords[1][1]):
            v=fourth(coords)
            if isinstance(v,str):
                if v=='bias':return ('time',)
            elif v<0:return ('quartic',)
        if len(p)>32:return None
        t=restrict(p)
        ends=[(i,i+1,2**r) for i,r in coords]
        if positive(t['E'],ends) or positive(-t['E'],ends):return ('E',)
        for name in ('penalty','gap1','gap2'):
            a=t[name]
            if positive(a,ends) or (name=='penalty' and a.min()>=0):return (name,'0')
            u=sep(a,t['E'])
            if u is not None:return (name,u)
    stack=sorted(todo,reverse=True);n=0;rows={};pending=[]
    def save():
        counts=Counter(v[0] for v in rows.values())
        emit('low-proof',nodes=n,counts=dict(counts),pending=len(pending),queued=len(stack))
        tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(dict(rows=rows,pending=pending+stack,parent=sha,counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())));os.replace(tmp,target)
    with stage('independent-low-partition'):
        while stack and n<limit:
            p=stack.pop();n+=1
            val=reason(p)
            if val:rows[p]=val
            elif len(p)>=42:pending.append(p)
            else:stack.extend((p+'1',p+'0'))
            if n%250==0:save()
        save()
        for prefix in todo:
            accounting([dict(path=p[20:]) for p in rows if p.startswith(prefix)],[p[20:] for p in pending+stack if p.startswith(prefix)])
        print(n,len(rows),len(pending),len(stack),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    target=ROOT_OUT/f'common-independent-{sys.argv[2]}.json';assert not target.exists()
    run(int(sys.argv[1]))
