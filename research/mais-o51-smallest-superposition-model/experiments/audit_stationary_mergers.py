"""Physical two-parameter transversality at the four positive-penalty cusps."""
from ordinary_kernel_controls import ball,arb,ctx,ROOT,Path,hashlib,json,stage,emit,sp,a,b,d,h,k
from unified_loss import chamber_loss
import flint,platform
T,w,y,i,j=sp.symbols('T w y i j')
coords=(d,T,h,k)
var=(*coords,w,sp.Symbol('C'),y,i,j)
def direction(p):return sum(u*p.diff(x) for u,x in zip((1,y,i,j),coords))
def evaluate(p,box):
    num,den=sp.cancel(p).as_numer_denom()
    def val(p):
        z=arb(0)
        for e,c in sp.Poly(p,*var,domain=sp.ZZ).terms():
            term=arb(int(c))
            for u,n in zip(box,e):
                if n:term*=u**n
            z+=term
        return z
    a0,b0=val(num),val(den);assert not b0.contains(0)
    return a0/b0
def determinant(rows):
    if len(rows)==1:return rows[0][0]
    return sum((-1)**i*x*determinant([r[:i]+r[i+1:] for r in rows[1:]]) for i,x in enumerate(rows[0]))
def check(row):
    S=sp.Rational(row['S']);rad=ball(row['radius'])
    box=[(ball(z)+arb(0,rad))*n for z,n in zip(row['center'],row['factors'])]
    assert len(box)==9 and box[6]<0 and box[1]>0 and ball(row['scaled_penalty'][0])>0
    assert ball(row['gap_against_axis'][0])>0
    strong=chamber_loss(S,1/(d*T),-1/T,(1-h)/T,'++-+')
    weak=chamber_loss(S,d/T,-1/T,(1-k)/T,row['code'])
    L=sp.Symbol('L')
    J=strong+w*weak+2*L/T**2
    # Evaluate derivatives at the stationary penalty only after differentiating.
    l0=sp.cancel(-T**2*(strong+w*weak-(1+w)*(1-S)/3+var[5])/2)
    val=lambda p:evaluate(p.subs(L,l0),box)
    assert val(l0)>0
    R=[[val(J.diff(u,v)) for v in coords[1:]] for u in coords[1:]]
    f=[val(direction(direction(J.diff(u)))) for u in coords[1:]]
    D=determinant(R);assert D>0
    # Schur-complement determinant computes the transverse correction.
    def border(vec,t):return determinant([r+[v] for r,v in zip(R,vec)]+[f+[t]])/D
    fourth=val(direction(direction(direction(direction(J)))))-3*(-border(f,arb(0)))
    assert row['fourth_sign']*fourth>0
    def column(p):
        return [val(direction(p)),border([val(p.diff(u)) for u in coords[1:]],val(direction(direction(p))))]
    cw=column(weak);cl=column(2/T**2)
    assert cl[0]>0 and (cl[0]+4*box[6]/box[1]**3).contains(0)
    delta=determinant([cw,cl]);assert not delta.contains(0)
    assert determinant([cw,cw]).contains(0)
    # lambda(d,w) defined by the profiled gradient. lambda_dw=delta/cl[0]^2.
    drift=delta/cl[0]**2
    third=-fourth/cl[0]
    return dict(S=row['S'],chart=row['code'],fourth=str(fourth),determinant=str(delta),penalty_derivative=str(cl[0]),mixed_derivative=str(drift),third_derivative=str(third),three_branch_side='higher w' if drift*third<0 else 'lower w')
def run():
    records=[];parents={}
    for name in ('common-positive-cusps-v1','interior-cusp-examples-v1'):
        path=ROOT/f'certificates/{name}.json';parents[name]=hashlib.sha256(path.read_bytes()).hexdigest()
        for row in json.loads(path.read_text())['rows']:
            if ball(row['scaled_penalty'][1])<0:continue
            with stage('physical-unfolding',S=row['S'],code=row['code']):
                records.append(check(row));emit('cusp-tested',completed=len(records),total=4)
                print(records[-1],flush=True)
    assert len(records)==4
    return dict(status='stationary cusps only, strictly above an axis',parents=parents,records=records,python=platform.python_version(),sympy=sp.__version__,flint=flint.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/stationary-mergers-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
