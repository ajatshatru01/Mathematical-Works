"""Independent fixed-strip replay. Integer power translation and Bernstein conversion."""
from ordinary_exact_rectangle import *
from audit_interior_radial import normalized
from nonaffine_schur import build as schur_build
from itertools import permutations
def independent_det(tag):
    ctx=flint.fmpz_mpoly_ctx.get(['s','d','h','k'])
    def lift(p,second):
        return ctx.from_dict({(i,j,0,k) if second else (i,j,k,0):int(c) for (i,j,k),c in p.terms()})
    first=[lift(x,False) for x in normalized('strong')]
    second=[lift(x,True) for x in normalized(tag)]
    K,L=second[2],second[8]
    P=K*first[7]-L*first[1];R=L*second[1]-K*second[7]
    def entries(row):
        _,_,_,XX,Xb,H,B,Y,J,YY,Yb,G=row
        return L*XX-K*YY,-K*Y,K*B,L*Xb-K*Yb,-K*J,L*H-K*G
    a,b,c,u,v,z=entries(first);i,j,l,m,n,t=entries(second)
    # Bias rows divided by R and P. Schur test depends only on determinant.
    M=[[R*a+P*i,R*b+P*j,R*u,P*m],[R*b+P*j,R*c+P*l,R*v,P*n],[u,v,z,0],[m,n,0,t]]
    det=0
    for perm in permutations(range(4)):
        value=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
        for row,col in enumerate(perm):value*=M[row][col]
        det+=value
    assert det
    det=det//det.content()
    for x in ctx.gens():
        for p in (x,1-x):
            while True:
                quotient,rem=divmod(det,p)
                if rem:break
                det=quotient
    return [[list(map(int,e)),int(c)] for e,c in det.terms()]
def independent_table(terms,box):
    deg=tuple(map(max,zip(*(e for e,c in terms))))
    v=np.zeros(tuple(n+1 for n in deg),dtype=object)
    for e,c in terms:v[tuple(e)]=int(c)
    for axis,(n,(l,r)) in enumerate(zip(deg,box)):
        denom=lcm(l.denominator,r.denominator)
        left=int(l*denom);span=int((r-l)*denom)
        scale=lcm(*(comb(n,i) for i in range(n+1)))
        M=np.array([[sum(comb(i,j)*comb(k,j)*(scale//comb(n,j))*span**j*left**(i-j)*denom**(n-i) for j in range(min(i,k)+1)) for i in range(n+1)] for k in range(n+1)],dtype=object)
        v=np.moveaxis(np.tensordot(M,v,axes=(1,axis)),0,axis)
        emit('independent-matrix',axis=axis)
    return v
def audit(code):
    src=ROOT_OUT/f'mixed-joint-{code}.json';data=json.loads(src.read_text())
    upper=F(data['upper']);assert upper==F(code.replace('_','/'))
    paths=[dict(path=p) for p in data['rows']]
    accounting(paths,data['pending'])
    try:accounting(paths[1:],data['pending'])
    except AssertionError:pass
    else:raise AssertionError('missing exclusion')
    with stage('independent-strip-restriction'):
        tables=setup(upper)
        todo=set(data['pending']);stack=[('',tables,[(1,2,3)]+[(0,1,1)]*3)];seen=set()
        while stack:
            p,t,e=stack.pop()
            if p in todo:continue
            if p in data['rows']:
                seen.add(p);name,*rest=data['rows'][p];a=t[name]
                if name=='E':assert positive(a,e) or positive(-a,e)
                else:
                    ratio=F(rest[0]);x=ratio.denominator*a+ratio.numerator*t['E']
                    assert positive(x,e) or (name in ('penalty','P','R') and x.min()>=0)
                if len(seen)%50==0:emit('strip-leaves',completed=len(seen),total=len(paths))
                continue
            axis=(1,2,3,0)[len(p)%4];lo,hi,n=e[axis];pairs={k:halves(v,axis) for k,v in t.items()}
            for bit in (0,1):
                box=list(e);box[axis]=(2*lo,lo+hi,2*n) if not bit else (lo+hi,2*hi,2*n)
                stack.append((p+str(bit),{k:v[bit] for k,v in pairs.items()},box))
        assert seen==set(data['rows'])
    with stage('reconstruct-physical-determinant'):
        terms=independent_det('mixed')
        stored=json.loads((ROOT_OUT/'schur-mixed-v1.json').read_text())['det']
        assert sorted(terms)==sorted(stored)
    with stage('direct-rectangle-sign'):
        box=hullbox(list(remaining(data)))
        for path in todo:
            for j,axis in enumerate((3,0,1,2)):
                bits=path[axis::4];n=2**len(bits);i=int(bits or '0',2)
                origin,end=(F(7,16),upper) if j==0 else (F(0),F(1))
                assert box[j][0]<=origin+(end-origin)*i/n<origin+(end-origin)*(i+1)/n<=box[j][1]
        z=independent_table(terms,box)
        assert z.min()>0 and not (-z).min()>0
    return dict(status='mixed strict singular winners excluded on closed strip',lower='7/16',upper=str(upper),separated=len(paths),determinant_boxes=len(todo),box=[[str(x),str(y)] for x,y in box],min_scaled=str(z.min()),missing_leaf_and_false_sign_rejected=True,inputs=data,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/f'certificates/mixed-ordinary-{sys.argv[1]}-v1.json';assert not out.exists()
    out.write_text(json.dumps(audit(sys.argv[1]),indent=2))
