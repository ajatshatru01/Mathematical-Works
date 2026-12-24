"""Global positivity using only the comparison polynomial and the local tubes."""
from singular_global import *
import numpy as np
def lower(key):
    p=gap(key)
    error=sum(abs(c)*sum(e[3:]) for e,c in p.terms())*Q(1,10**32)
    return sp.Poly(p.as_expr().subs(dict(zip((W,L,V),map(nearest,center[2:]))))-error,*A)
def run(key,tubes):
    with stage('gap-cover',chart=str(key)):
        box=[(Q(0),Q(1))]*3
        t=coefficients(lower(key),box)
        stack=[('',box,t)];rows={};pending=[];n=0
        tube=tubes.get(key)
        while stack:
            path,box,t=stack.pop();n+=1
            if t.min()>0:rows[path]='gap'
            elif tube and all(max(abs(a-x),abs(b-x))+err<=r for (a,b),x,r,err in zip(box,[*center[:2],int(key[1]=='++--')],[Q(tube['width'])]*2+[Q(tube['r'])],[radius,radius,0])):rows[path]='tube'
            elif len(path)>=75 or t.max()<=0:pending.append(path)
            else:
                axis=len(path)%(2 if key[1]=='++++' else 3);lo,hi=box[axis];mid=(lo+hi)/2
                pair=halves(t,axis)
                for bit in (1,0):
                    child=list(box);child[axis]=(mid,hi) if bit else (lo,mid)
                    stack.append((path+str(bit),child,pair[bit]))
            if n%2000==0:emit('gap-progress',chart=str(key),nodes=n,queued=len(stack),pending=len(pending))
            if n>=100000:pending.extend(x[0] for x in stack);break
        print(key,n,Counter(rows.values()),len(pending),flush=True)
        return dict(key=key,rows=rows,pending=pending)
if __name__=='__main__':
    inp=ROOT/'experiments/output/singular-tube-v1.json'
    tubes={(0,row['code']):row for row in json.loads(inp.read_text())}
    out=ROOT/'experiments/output/singular-gap-cover-v1.json';assert not out.exists()
    result=dict(charts=[],root_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),tube_sha256=hashlib.sha256(inp.read_bytes()).hexdigest())
    for key in systems():
        result['charts'].append(run(key,tubes));out.write_text(json.dumps(result))
