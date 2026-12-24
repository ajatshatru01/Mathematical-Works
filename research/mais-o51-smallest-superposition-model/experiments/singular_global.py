"""Exact branch-and-bound at the singular seam root. Every unresolved box is retained."""
from singular_witness import *
from integer_bernstein_cover import coefficients,halves
from collections import Counter
import hashlib,sys
from fractions import Fraction as F
src=ROOT/'experiments/output/singular-root-4-5.json'
data=json.loads(src.read_text());center=list(map(Q,data['center']));radius=Q(data['radius'])
def nearest(x,n=10**32):return Q(round(x*n),n)
def testpolys(key):
    K,T,B=[p.as_expr().subs(s,S) for p in systems()[key]]
    sub={W:nearest(center[2]),L:nearest(center[3]),V:nearest(center[4])}
    def approx(expr):
        p=sp.Poly(expr,*A,W,L,V)
        error=sum(abs(c)*sum(e[3:]) for e,c in p.terms())*Q(1,10**32)
        return sp.Poly(p.as_expr().subs(sub),*A),error
    gap0,err=approx((K-V)*T-B**2)
    tests={'gap':gap0-err}
    if key[0] or key[1]=='++++':return tests
    eq=[approx(2*B.diff(x)*T-B*T.diff(x)) for x in A]
    at=dict(zip(A,[nearest(center[0]),nearest(center[1]),int(key[1]=='++--')]))
    M=sp.Matrix([[p.diff(x).eval(at) for x in A] for p,_ in eq])
    inv=M[:2,:2].inv()
    U=sp.eye(3);U[:2,:2]=inv;U[2,:2]=-M[2,:2]*inv
    for i in range(3):
        row=[nearest(u,10**18) for u in U[i,:]]
        poly=sum(a*p for a,(p,_) in zip(row,eq));error=sum(abs(a)*e for a,(_,e) in zip(row,eq))
        tests[str(i)+'+']=poly-error;tests[str(i)+'-']=-poly-error
    return tests
def local(key,box,r):
    if key[0] or key[1]=='++++':return False
    return all(max(abs(a-x),abs(b-x))+radius<=r for (a,b),x in zip(box,[*center[:2],int(key[1]=='++--')]))
def cover(key,r,limit):
    with stage('tests',chart=str(key)):
        tests=testpolys(key);box=[(Q(0),Q(1))]*3
        t={k:coefficients(p,box) for k,p in tests.items()}
    stack=[('',box,t)];rows={};pending=[];n=0
    with stage('exact-exclusion',chart=str(key)):
        while stack:
            path,box,t=stack.pop();n+=1
            why=next((k for k,v in t.items() if v.min()>0),None)
            if why:rows[path]=why
            elif local(key,box,r):rows[path]='local'
            elif len(path)>=108:pending.append(path)
            else:
                axis=len(path)%(2 if key[1]=='++++' else 3)
                pairs={k:halves(v,axis) for k,v in t.items() if v.max()>0}
                if not pairs:pending.append(path);continue
                lo,hi=box[axis];mid=(lo+hi)/2
                for bit in (1,0):
                    child=list(box);child[axis]=(mid,hi) if bit else (lo,mid)
                    stack.append((path+str(bit),child,{k:v[bit] for k,v in pairs.items()}))
            if n%1000==0:emit('tree',chart=str(key),visited=n,excluded=len(rows),pending=len(pending),queued=len(stack))
            if n>=limit:pending.extend(x[0] for x in stack);break
    print(key,n,Counter(rows.values()),len(pending),flush=True)
    return dict(key=key,rows=rows,pending=pending)
if __name__=='__main__':
    r=Q(1,10**int(sys.argv[1]));out=ROOT/f'experiments/output/singular-global-{sys.argv[1]}.json'
    assert not out.exists()
    result=dict(r=str(r),charts=[],root_sha256=hashlib.sha256(src.read_bytes()).hexdigest())
    for key in systems():
        result['charts'].append(cover(key,r,30000));out.write_text(json.dumps(result))
