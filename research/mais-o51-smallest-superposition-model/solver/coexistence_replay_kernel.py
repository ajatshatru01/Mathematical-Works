"""Independent interval proof engine for S=3/5,I=1,lambda=exact coexistence value. Adapted from the frozen target engine; no search heuristics."""
from pathlib import Path
import sys
import json
from fractions import Fraction
from flint import arb
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebraic'))
from chamber_kernels import CHAMBER_F, CHAMBER_GRAD, CHAMBER_HESS

S=arb(3)/5
_TIE=json.loads((Path(__file__).resolve().parents[1]/'certificates/exact-tie-three-fifths.json').read_text())
POS=('----','---+','--++','-+-+','-+++','++++')
NEG=('----','-+--','-+-+','++--','++-+','++++')

def point(s):
    r=Fraction(s); return arb(r.numerator)/arb(r.denominator)
def interval(lo,hi): return point(lo).union(point(hi))
def hull(xs):
    out=xs[0]
    for x in xs[1:]: out=out.union(x)
    return out
def codes(a,z,b,sign):
    corners=(b,a+b,z+b,a+z+b)
    return [c for c in (POS if sign>0 else NEG)
            if all(not (v<0 if s=='+' else v>0) for v,s in zip(corners,c))]
def fv(a,z,b,c): return arb(2)/15 if c=='----' else arb(CHAMBER_F[c](S,a,z,b))
def gv(a,z,b,c): return [arb(0)]*3 if c=='----' else [arb(f(S,a,z,b)) for f in CHAMBER_GRAD[c]]
def hv(a,z,b,c):
    if c=='----': return [[arb(0) for _ in range(3)] for _ in range(3)]
    h=list(map(arb,CHAMBER_HESS[c](S,a,z,b)))
    return [[h[0],h[1],h[2]],[h[1],h[3],h[4]],[h[2],h[4],h[5]]]
def block(a,z,b,am,zm,bm,sign):
    cs=codes(a,z,b,sign); cm=codes(am,zm,bm,sign)
    if not cs or not cm: raise ValueError('No compatible chamber')
    # Hull also at rounded center, so no arbitrary chamber choice at interfaces.
    f=hull([fv(am,zm,bm,c) for c in cm])
    gs=[gv(am,zm,bm,c) for c in cm]
    g=[hull([row[j] for row in gs]) for j in range(3)]
    hs=[hv(a,z,b,c) for c in cs]
    h=[[hull([row[i][j] for row in hs]) for j in range(3)] for i in range(3)]
    return f,g,h

def bias_derivative(a,z,b,sign):
    am,zm=arb(a.mid()),arb(z.mid())
    _,g,h=block(a,z,b,am,zm,b,sign)
    return g[2]+h[2][0]*(a-am)+h[2][1]*(z-zm)

def verify_bias(a,t,ends,sign):
    lo,hi=map(point,ends)
    if not lo<hi: raise ValueError('Empty bias interval')
    # Restrict to the nondead upper region; positive-sign sublevel uniqueness
    # and negative-sign global uniqueness identify the bracketed minimum.
    if not lo > -a: return None
    if not bias_derivative(a,sign*t,lo,sign)<0: return None
    if not bias_derivative(a,sign*t,hi,sign)>0: return None
    return lo.union(hi)

def full(t,a,b1,b2,sign):
    tm,am,bm1,bm2=map(lambda x:arb(x.mid()),(t,a,b1,b2))
    c=t*t/a; cm=tm*tm/am
    f1,g1,h1=block(a,sign*t,b1,am,sign*tm,bm1,sign)
    f2,g2,h2=block(c,sign*t,b2,cm,sign*tm,bm2,sign)
    qt,qa=2*t/a,-t*t/(a*a)
    qt0,qa0=2*tm/am,-tm*tm/(am*am)
    g=[sign*(g1[1]+g2[1])+qt0*g2[0]+tm*4*regularization(),
       g1[0]+qa0*g2[0],g1[2],g2[2]]
    j1=[[0,1,0,0],[sign,0,0,0],[0,0,1,0]]
    j2=[[qt,qa,0,0],[sign,0,0,0],[0,0,0,1]]
    h=[[arb(0) for _ in range(4)] for _ in range(4)]
    for j,hh in ((j1,h1),(j2,h2)):
        for u in range(4):
            for v in range(u,4):
                for k in range(3):
                    for l in range(3):
                        if isinstance(j[k][u],int) and j[k][u]==0: continue
                        if isinstance(j[l][v],int) and j[l][v]==0: continue
                        h[u][v]+=j[k][u]*hh[k][l]*j[l][v]
    gc=hull([gv(c,sign*t,b2,cc)[0] for cc in codes(c,sign*t,b2,sign)])
    h[0][0]+=2*gc/a+4*regularization()
    h[0][1]+=-2*t*gc/(a*a)
    h[1][1]+=2*t*t*gc/(a*a*a)
    for u in range(4):
        for v in range(u): h[u][v]=h[v][u]
    dx=[t-tm,a-am,b1-bm1,b2-bm2]
    grad=[g[i]+sum(h[i][j]*dx[j] for j in range(4)) for i in range(4)]
    value=f1+f2+tm*tm*2*regularization()+sum(g[i]*dx[i] for i in range(4))
    # dx_i * dx_i encloses the square, including all rounding uncertainty.
    value+=sum(h[i][j]*dx[i]*dx[j]*(arb(1)/2 if i==j else 1)
               for i in range(4) for j in range(i,4))
    return value,grad,h

def positive_definite(h):
    l=[[arb(0) for _ in range(4)] for _ in range(4)]; piv=[]
    for i in range(4):
        p=h[i][i]-sum(l[i][k]*l[i][k]*piv[k] for k in range(i))
        if not p>0: return False
        piv.append(p)
        for j in range(i+1,4):
            l[j][i]=(h[j][i]-sum(l[j][k]*l[i][k]*piv[k] for k in range(i)))/p
    return True

LOCAL=(('630377856061083/1000000000000000', '630379856061083/1000000000000000'), ('630377856061083/1000000000000000', '630379856061083/1000000000000000'), ('13087158083749023/100000000000000000', '13087358083749023/100000000000000000'), ('13087158083749023/100000000000000000', '13087358083749023/100000000000000000'))

def regularization():
    # Exact root is validated by the separate tie checker. Every evaluation
    # encloses its stored isolating interval using outward Horner arithmetic.
    cert=_TIE
    r=interval(*cert['root_interval']);out=arb(0)
    for coefficient in cert['lambda_coefficients']:out=out*r+point(coefficient)
    return out

def local_box_valid():
    xs=[interval(*e) for e in LOCAL]
    if codes(xs[1],-xs[0],xs[2],-1)!=['++-+']:return False
    if codes(xs[0]*xs[0]/xs[1],-xs[0],xs[3],-1)!=['++-+']:return False
    h=full(*xs,-1)[2]
    nums=((124312477, 0, 0, 0), (68133107, 294947830, 0, 0), (-80012423, -328461813, 128382507, 0), (-39748324, 460374333, -97326720, 161104185))
    p=[[arb(n)/10**8 for n in row] for row in nums]
    transformed=[[sum(p[i][u]*h[u][v]*p[j][v] for u in range(4) for v in range(4)) for j in range(4)] for i in range(4)]
    return all(transformed[i][i]>sum(abs(transformed[i][j]) for j in range(4) if j!=i) for i in range(4))

def reason(box,sign,brackets):
    t,a=interval(*box[:2]),interval(*box[2:])
    b1=verify_bias(a,t,brackets[0],sign)
    b2=verify_bias(t*t/a,t,brackets[1],sign)
    if b1 is None or b2 is None: return None
    if sign<0 and all(interval(*e).contains(x) for e,x in zip(LOCAL,(t,a,b1,b2))):
        return 'local'
    val,grad,_=full(t,a,b1,b2,sign)
    if val>point('7/75'): return 'loss'
    if any(not g.contains(0) for g in grad): return 'gradient'
    return None

def positive_bias_leaf(alpha_bounds,t_bounds,b_bounds):
    if Fraction(b_bounds[1])<=-Fraction(alpha_bounds[1]):return 'lower_region'
    a,t,b=interval(*alpha_bounds),interval(*t_bounds),interval(*b_bounds)
    am,tm,bm=map(lambda x:arb(x.mid()),(a,t,b))
    f,g,h=block(a,t,b,am,tm,bm,1)
    dx=(a-am,t-tm,b-bm)
    derivative=g[2]+sum(h[2][j]*dx[j] for j in range(3))
    if not derivative.contains(0):return 'derivative'
    val=f+sum(g[i]*dx[i] for i in range(3))
    val+=sum(h[i][j]*dx[i]*dx[j]*(arb(1)/2 if i==j else 1)
             for i in range(3) for j in range(i,3))
    if val>point('7/75'):return 'loss'
    return None

def gradient_data(box,sign,brackets):
    t,a=interval(*box[:2]),interval(*box[2:])
    b1=verify_bias(a,t,brackets[0],sign)
    b2=verify_bias(t*t/a,t,brackets[1],sign)
    if b1 is None or b2 is None:raise ValueError('Invalid bias brackets')
    xs=(t,a,b1,b2); center=tuple(arb(x.mid()) for x in xs)
    _,g0,h0=full(*center,sign)
    _,_,h=full(*xs,sign)
    return g0,h,[x-m for x,m in zip(xs,center)],h0

def linear_gradient(data,row):
    if len(row)!=4:raise ValueError('Gradient combination needs four coefficients')
    coefficients=list(map(point,row));g0,h,dx,_=data
    # Combine Hessian entries BEFORE multiplying by interval displacements.
    # Any exact rational row is valid: a stationary gradient has zero dot product.
    return sum(coefficients[i]*g0[i] for i in range(4))+sum(
        sum(coefficients[i]*h[i][j] for i in range(4))*dx[j] for j in range(4))
