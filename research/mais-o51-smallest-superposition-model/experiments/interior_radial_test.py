"""Audit scalar radial Schur signs on the three normalized open cubes."""
from nonaffine_schur import *
from integer_bernstein_cover import coefficients,halves
from replay_affine_exact_cover import positive
from pathlib import Path
from collections import Counter
import hashlib
def forms(tag):
    M=chamber_moment(s,a,-1,b,'++--' if tag=='mixed' else '++-+')
    B=M.diff(a);D=M.diff(b);N=B.diff(b)
    H=N*M.diff(b,2)-D*B.diff(b,2)
    expr=[B*H-D*N**2,N*B-D*B.diff(a)]
    sub={a:1/d,b:1-h} if tag=='strong' else {a:d,b:1-d*h if tag=='common' else (1-d)*h}
    out=[]
    for z in expr:
        n,m=sp.fraction(sp.cancel(z.subs(sub)))
        assert m.subs(d,1)>0 and len(sp.Poly(m,d).terms())==1
        out.append(sp.Poly(n,s,d,h))
    return out
def run(tag):
    with stage('scalar-radial',chart=tag):
        ps=forms(tag)
        stack=[('',[coefficients(p,[(0,1)]*3) for p in ps],[(0,1,1)]*3)]
        rows={};pending=[];n=0
        while stack:
            path,t,e=stack.pop();n+=1
            if positive(t[0],e):rows[path]='radial'
            elif t[1].min()>=0:rows[path]='signal'
            elif len(path)>=15 or all(z.max()<0 for z in t):pending.append(path)
            else:
                axis=len(path)%3;lo,hi,den=e[axis];pairs=[halves(v,axis) for v in t]
                for bit in (1,0):
                    ee=list(e);ee[axis]=(lo+hi,2*hi,2*den) if bit else (2*lo,lo+hi,2*den)
                    stack.append((path+str(bit),[v[bit] for v in pairs],ee))
            if n%500==0:emit('progress',chart=tag,visited=n,pending=len(pending),stack=len(stack))
        print(tag,n,Counter(rows.values()),len(pending),pending[:3],flush=True)
        return dict(rows=rows,pending=pending)
if __name__=='__main__':
    path=ROOT/'experiments/output/radial-single-v1.json';assert not path.exists()
    data={}
    for tag in ('strong','mixed','common'):
        data[tag]=run(tag);path.write_text(json.dumps(data))
