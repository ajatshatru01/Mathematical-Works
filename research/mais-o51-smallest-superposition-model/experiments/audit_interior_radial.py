"""Independent integer replay of transverse regularity, including all rank-zero cases."""
from resolve_radial_five import *
from audit_radial_bound import run as high
from unified_loss import chamber_loss
import platform
from functools import lru_cache
from math import lcm
from collections import defaultdict
def normalized(tag):
    # Derive moments from the original physical loss, with scale r and bias r*b.
    r=sp.Symbol('r')
    code='++--' if tag=='mixed' else '++-+'
    loss=sp.Poly(chamber_loss(s,r*a,-r,r*b,code),r)
    A,B=loss.nth(2),-loss.nth(1)
    assert sp.cancel(loss.nth(0)-q/3)==0
    strong=tag=='strong';sign=1 if strong else -1
    sub={a:1/d,b:1-h} if strong else {a:d,b:1-d*h if tag=='common' else (1-d)*h}
    def norm(z):return sp.Poly(sp.cancel((12*d*d*z).subs(sub)),s,d,h,domain=sp.ZZ)
    def row(z):
        return [norm(t) for t in (z,sign*a*z.diff(a),z.diff(b),a*z.diff(a)+a*a*z.diff(a,2),sign*a*z.diff(a,b),z.diff(b,2))]
    return row(A)+row(B)
def strip(p):
    assert not p.is_zero
    for x in p.gens:
        for z in (x,1-x):
            t=sp.Poly(z,*p.gens,domain=sp.ZZ)
            while p.rem(t).is_zero:p=p.exquo(t)
    return p.primitive()[1]
def global_tests(first,second):
    def lift(p,weak):
        return sp.Poly.from_dict({(i,j,0,k) if weak else (i,j,k,0):v for (i,j,k),v in p.terms()},s,d,h,globals()['k'],domain=sp.ZZ)
    A,X,H,_,_,_,B,Y,J,*_= [lift(z,False) for z in first]
    C,U,K,_,_,_,D,V,L,*_= [lift(z,True) for z in second]
    P=K*Y-L*X;R=L*U-K*V
    const=lambda z:sp.Poly(z,s,d,h,k,domain=sp.ZZ)
    value=(P+R)*K*const(8*d*d*q)-L*(R*B+P*D);axis=const(24*d*d*v)
    raw=dict(E=L*H-K*J,P=P,R=R,penalty=K*(R*B+P*D)-2*L*(R*A+P*C),gap1=value-axis*P*K,gap2=value-axis*R*K,swap=(R-P)*(L*(C-A)-K*(D-B)))
    return {name:strip(z) for name,z in raw.items()}
def scalar(first,sign):
    A,X,D,XX,Xb,H,B,Y,N,YY,Yb,G=first
    # Compute 2 by 2 bordered minors of the lifted three-coordinate Hessian.
    m=[[N*XX-D*YY,-D*Y,N*Xb-D*Yb],[-D*Y,D*B,-D*N],[N*Xb-D*Yb,-D*N,N*H-D*G]]
    ps=[sign*(D*Y-N*X)*m[2][2]]+[m[i][j]*m[2][2]-m[i][2]*m[2][j] for i,j in ((0,0),(0,1),(1,1))]
    for x in (s,d,h):
        for z in (x,1-x):
            t=sp.Poly(z,s,d,h,domain=sp.ZZ)
            while all(p.rem(t).is_zero for p in ps):ps=[p.exquo(t) for p in ps]
    deg=tuple(map(max,zip(*(z.degree_list() for z in ps))))
    pairs=[coefficients(z,[(0,1)]*3,with_scale=True,degrees=deg) for z in ps]
    den=lcm(*(int(m) for _,m in pairs))
    table=np.stack([t*(den//int(m)) for t,m in pairs],axis=3)
    @lru_cache(maxsize=48)
    def sub(path):
        if not path:return table
        return halves(sub(path[:-1]),path[-1][0])[path[-1][1]]
    @lru_cache(maxsize=None)
    def bounds(path):
        t=sub(path).reshape(-1,4)
        return [(int(a),int(b)) for a,b in zip(t.min(axis=0),t.max(axis=0))]
    return bounds
def mul(a,b):
    q=[i*j for i in a for j in b];return min(q),max(q)
def check_pair(A,B):
    if A[0][1]<0 or B[0][1]<0:return 'signal'
    a,b,c=[tuple(x+y for x,y in zip(mul(A[0],v),mul(B[0],u))) for u,v in zip(A[1:],B[1:])]
    if a[1]<0 or c[1]<0:return 'negative'
    if c[0]>0:return 'positive-radial'
    if b[0]>0 or b[1]<0:return 'nonzero-cross'
    raise AssertionError((a,b,c))
def low(path):
    bits=path[1::4]
    return int(bits or '0',2)*16<7*2**len(bits)
def verify_tree(tag,first,second):
    folder=ROOT/'experiments/output'
    data=json.loads((folder/f'coupled-{tag}-20.json').read_text())
    assert not data['frontier']
    rows=data['rows']
    accounting([{'path':p} for p in rows],[])
    try:accounting([{'path':p} for p in list(rows)[1:]],[])
    except AssertionError:pass
    else:raise AssertionError('incomplete partition accepted')
    leaves={p:r for p,r in rows.items() if low(p)}
    if tag=='common':
        last=json.loads((folder/'radial-last-five-v3.json').read_text());assert not last['pending']
        for p in {x[:20] for x in last['answers']}:
            del leaves[p]
            children=[z for z in last['answers'] if z.startswith(p)]
            accounting([{'path':z[len(p):]} for z in children],[])
            for z in children:leaves[z]='poly:absE' if last['answers'][z]=='bias' else last['answers'][z]
    tests=global_tests(first,second);proof={};tab=defaultdict(list)
    for path,r in leaves.items():
        if r.startswith('poly:'):tab[r.split(':')[1].lstrip('-').replace('absE','E')].append(path)
    for name,paths in tab.items():
        with stage('integer-tree',chart=tag,polynomial=name,targets=len(paths)):
            poly=tests[name];targets=set(paths);prefix={z[:i] for z in paths for i in range(len(z))}
            stack=[('',coefficients(poly,[(0,1)]*4),[(0,1,1)]*4)];done=0
            while stack:
                p,t,ends=stack.pop()
                if p in targets:
                    if name=='E':assert positive(t,ends) or positive(-t,ends)
                    elif name in ('P','R','penalty'):assert t.max()<=0
                    elif name=='swap':assert positive(-t,ends)
                    else:assert positive(t,ends)
                    proof[p]=name;done+=1
                    if done%500==0:emit('replay-tree',completed=done,total=len(paths),chart=tag)
                    continue
                axis=(1,0,2,3)[len(p)%4];a,b,n=ends[axis]
                for bit,vv in enumerate(halves(t,axis)):
                    z=p+str(bit)
                    if z not in targets and z not in prefix:continue
                    ee=list(ends);ee[axis]=(a+b,2*b,2*n) if bit else (2*a,a+b,2*n)
                    stack.append((z,vv,ee))
            assert done==len(paths)
    todo=sorted(set(leaves)-set(proof))
    if todo:
        with stage('integer-schur',chart=tag,total=len(todo)):
            left,right=scalar(first,1),scalar(second,-1)
            for idx,p in enumerate(todo):
                path=[((1,0,2,3)[i%4],int(b)) for i,b in enumerate(p)]
                u=left(tuple((a,b) for a,b in path if a!=3))
                v=right(tuple((min(2,a),b) for a,b in path if a!=2))
                proof[p]=check_pair(u,v)
                if idx%250==0:emit('replay-schur',completed=idx+1,total=len(todo))
    assert proof.keys()==leaves.keys()
    # The complementary subtrees are entirely above the low-S cut.
    other=[p for p in rows if not low(p)]
    accounting([{'path':p} for p in proof],other)
    print(tag,Counter(proof.values()),flush=True)
    return dict(low=proof,high=other,counts=dict(Counter(proof.values())))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/interior-transverse-regularity-v1.json';assert not out.exists()
    result={'source':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'python':platform.python_version(),'sympy':sp.__version__}
    with stage('high-sparsity-replay'):
        result['above']={tag:high(tag) for tag in ('strong','mixed','common')}
    with stage('strong-loss'):first=normalized('strong')
    for tag in ('mixed','common'):
        with stage('rebuild-and-replay',chart=tag):
            result[tag]=verify_tree(tag,first,normalized(tag))
            (ROOT/f'experiments/output/transverse-{tag}-checked.json').write_text(json.dumps(result[tag]))
    result.update(status='verified transverse positivity at any interior global winner',missing_leaf_rejected=True)
    out.write_text(json.dumps(result))
