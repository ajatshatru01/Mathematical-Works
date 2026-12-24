"""Replay curved ratio obstructions and common bridge from the moment representation."""
from mixed_joint_strip import *
import platform
def run():
    reports={}
    for tag in ('common','mixed'):
        with stage('moment-replay',chart=tag):
            def row(x,beta,mode):
                p=chamber_moment(s,a,-1,b,mode)
                return [sp.cancel(y.subs({a:x,b:beta})) for y in (p.diff(b),p.diff(a,b),p.diff(a),a*p.diff(a),a*p.diff(a,2))]
            H,J,B,X,Y=row(1/d,1-h,'++-+')
            K,L,D,U,V=row(d,1-d*k if tag=='common' else (1-d)*k,'++-+' if tag=='common' else '++--')
            den=9-s if tag=='common' else 1+s
            ratio=(4 if tag=='common' else 1)*(1-s)/den
            def pol(z):
                num,den0=sp.cancel(z).as_numer_denom()
                assert positive(coefficients(sp.Poly(den0,s,d,h,k),[(0,1)]*4),[(0,1,1)]*4)
                return sp.Poly(num,s,d,h,k)
            val=pol((H*L-K*J).subs(d,d*ratio))
            grid=coefficients(val,[(0,1)]*4)
            ends=[(0,1,1),(0,1,2),(0,1,1),(0,1,1)]
            assert positive(grid,ends) and not positive(-grid,ends)
            reports[tag]=dict(degree=list(map(int,val.degree_list())),bound=str(ratio))
            if tag=='common':
                # U,V here are unsigned weak logarithmic derivatives.
                P=K*Y-L*X;R=K*V-L*U
                gap=pol(2*K*((P+R)*q/3-P*v)-L*(R*B+P*D))
    with stage('bridge-replay'):
        src=ROOT/'certificates/ordinary-common-bridge-v1.json'
        data=json.loads(src.read_text());points=[[F(z) for z in x] for x in data['points']]
        radius=F(data['radius']);assert radius==F(1,1000)
        orig=ROOT/'certificates/common-positive-cusps-v1.json'
        assert hashlib.sha256(orig.read_bytes()).hexdigest()==data['parent']
        records=json.loads(orig.read_text())['rows']
        assert len(records)==len(points)==3
        for row,point in zip(records,points):
            def bounds(j):
                x=F(row['center'][j]);r=F(row['radius']);m=row['factors'][j]
                return ((x-r)*m,(x+r)*m)
            dl,dr=bounds(0);cl,cr=bounds(3);assert dl>0 and cl>0
            for x,(lo,hi) in zip(point,[(F(row['S']),)*2,(dl,dr),bounds(2),(cl/dr,cr/dl)]):
                assert x-radius<lo<=hi<x+radius
        for i in (0,1):
            rows=[x for x in data['rows'] if x['segment']==i]
            accounting(rows,[])
            for row in rows:
                assert row['axis']==1
                a0,b0=points[i:i+2]
                for bit in row['path']:
                    mid=[(x+y)/2 for x,y in zip(a0,b0)]
                    if bit=='0':b0=mid
                    else:a0=mid
                box=[(min(x,y)-radius,max(x,y)+radius) for x,y in zip(a0,b0)]
                z=coefficients(gap,box)
                assert z.min()>0 and (-z).max()<0
                emit('axis-replay',segment=i,path=row['path'])
        reports['bridge']=dict(rows=len(data['rows']),parent=hashlib.sha256(src.read_bytes()).hexdigest())
    return dict(checked=reports,python=platform.python_version(),sympy=sp.__version__,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/ordinary-bounds-audit-v1.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
