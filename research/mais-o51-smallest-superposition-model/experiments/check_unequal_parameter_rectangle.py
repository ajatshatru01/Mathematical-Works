"""Quantitative continuation of the anchor threshold and complete ray.

All parameter bounds are rational mean-value bounds on polynomial predicates.
Numerical LDL rounding chooses a basis only; no numerical sign is trusted.
"""
import json
import sys
from pathlib import Path
from functools import lru_cache
from itertools import product
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit,pieces
from parameter_bernstein_margin import RadiusAudit,controls

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage

importance,ell=sp.symbols('importance ell')
VARS=(d,f,g)
PARAMS=(s,importance)
CENTER={s:Q(3,5),importance:Q(9,10)}
GENS=(*VARS,ell,*PARAMS)
def poly(p):
    return sp.Poly(p,*GENS)
def at(p,sub):
    return poly(p.as_expr().subs(sub))
def anchor(p):
    return p.as_expr().subs(CENTER)

@lru_cache(None)
def systems():
    rows={}
    _,A,B=next(x for x in pieces(-1,1,f) if x[0]=='++-+')
    for orientation,(m,n) in enumerate(((1,importance),(importance,1))):
        for code,C,E in pieces(-1,d*d,g):
            if code not in ('++--','++-+','++++'):
                continue
            K=poly((m+n)*q/3+n*(v-q/3)*int(code=='++++'))
            T=poly(sp.cancel(m*A+n*C)+2*ell*d*d)
            B0=poly(sp.cancel(m*B+n*E))
            rows[orientation,code]=(K,T,B0)
    return rows

def congruence(matrix,point,rounded=True):
    evaluated=sp.Matrix([[p.as_expr().subs({**point,**CENTER}) for p in row] for row in matrix])
    low,_=evaluated.LDLdecomposition(hermitian=False)
    W=low.inv()
    if rounded:
        W=W.applyfunc(lambda z:Q(round(float(z)*10000),10000))
    assert W.det()!=0
    return [[sum((matrix[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),poly(0))
             for j in range(3)] for i in range(3)]

def equations(T,B):
    return [2*B.diff(x)*T-B*T.diff(x) for x in VARS]

def precondition(eq,point):
    expr=sp.Matrix([p.as_expr() for p in eq])
    W=expr.jacobian(VARS).subs({**point,**CENTER}).inv()
    return [sum((eq[j]*W[i,j] for j in range(3)),poly(0)) for i in range(3)]

def threshold(audit):
    from check_unequal_jump_rectangle import verify
    from check_unequal_three_fifths_threshold import center,box
    verify()  # supplies positive threshold and attainment on the outer box
    sub=dict(zip(VARS,center));sub[ell]=0
    rows={}
    for key,(K,T,B) in systems().items():
        debt=K-poly(importance*v)
        A=at(T,{ell:0})
        E=B*B-debt*A
        rows[key]=(debt,E,B)
        audit.cover([debt],[unit]*3+[unit],f'threshold:{key}:positive-debt')
    debt0,E0,_=rows[0,'++-+']
    Ew=at(E0,sub)
    for key,(debt,E,B) in rows.items():
        print('threshold exclusion',key,flush=True)
        gap=Ew*debt*poly(d*d)-E*debt0*center[0]**2
        while gap and gap.rem(poly(d)).is_zero:
            gap=gap.exquo(poly(d))
        tests=[gap]
        if key==(0,'++-+'):
            eq=precondition([poly(d)*E.diff(d)-2*E,E.diff(f),E.diff(g)],sub)
            tests += [sign*p for p in eq for sign in (-1,1)]
            region=[unit]*4
            for j,(lo,hi) in enumerate(box):
                for part in ((region[j][0],lo),(hi,region[j][1])):
                    dom=region.copy();dom[j]=part
                    audit.cover(tests,dom,f'threshold:{key}:outside-{j}')
                region[j]=(lo,hi)
        else:
            audit.cover(tests,[unit]*4,f'threshold:{key}:excluded')
    # -d^4 Hessian of E/d^2, a positive parameter multiple of threshold.
    E=E0
    matrix=[[(-poly(d*d)*E.diff(x).diff(y)
              +(4*poly(d)*E.diff(d)-6*E if i==j==0 else
                2*poly(d)*E.diff(y if i==0 else x) if i==0 or j==0 else 0))
             for j,y in enumerate(VARS)] for i,x in enumerate(VARS)]
    matrix=congruence(matrix,sub,rounded=False)
    for i in range(3):
        others=[j for j in range(3) if j!=i]
        for signs in product((-1,1),repeat=2):
            p=matrix[i][i]+sum((sign*matrix[i][j] for sign,j in zip(signs,others)),poly(0))
            audit.cover([p],box+[unit],f'threshold:concavity-{i}-{signs}')
    _,_,B=rows[0,'++-+']
    for label,p,dom in (
        ('interference',debt0*poly(d)-B/2,box+[unit]),
        ('upper-penalty',Q(54,1000)*debt0*poly(d*d)-E0,box+[unit]),
        ('lower-penalty',Ew-Q(538,10000)*debt0*center[0]**2,[unit]*4),
        ('scale-bound',poly(Q(11,13)**2*q-3*v),[unit]*4)):
        audit.cover([p],dom,'threshold:'+label)
    print('threshold certified radius',audit.decimal_radius(),flush=True)

@lru_cache(None)
def curvature():
    _,T,B=systems()[0,'++-+']
    return [[-(2*B.diff(x)*B.diff(y)+2*B*B.diff(x).diff(y))*T*T
             +2*B*(B.diff(x)*T.diff(y)+B.diff(y)*T.diff(x))*T
             +B*B*T.diff(x).diff(y)*T-2*B*B*T.diff(x)*T.diff(y)
             for y in VARS] for x in VARS]

def panel(audit,record,index):
    band=tuple(map(Q,record['penalty']))
    box=[tuple(map(Q,row)) for row in record['box']]
    point=dict(zip(VARS,map(Q,record['trial'])))
    assert all(0<lo<point[x]<hi<1 for x,(lo,hi) in zip(VARS,box))
    K0,T0,B0=systems()[0,'++-+']
    Tw,Bw=at(T0,point),at(B0,point)
    audit.cover([Tw],[unit]*3+[band],f'panel-{index}:trial-T')
    audit.cover([Bw],[unit]*3+[band],f'panel-{index}:trial-B')
    for key,(K,T,B) in systems().items():
        print('panel',index,'chamber',key,flush=True)
        tests=[(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw,T/2-poly(d)*B]
        eq=equations(T,B)
        if key==(0,'++-+'):
            eq=precondition(eq,{**point,ell:sum(band)/2})
        tests += [sign*p for p in eq for sign in (-1,1)]
        region=[(Q(1,24),Q(1)),unit,unit,band]
        if key==(0,'++-+'):
            for j,(lo,hi) in enumerate(box):
                for part in ((region[j][0],lo),(hi,region[j][1])):
                    dom=region.copy();dom[j]=part
                    audit.cover(tests,dom,f'panel-{index}:{key}:outside-{j}')
                region[j]=(lo,hi)
        else:
            audit.cover(tests,region,f'panel-{index}:{key}:excluded')
    print('panel',index,'curvature',flush=True)
    matrix=congruence(curvature(),{**point,ell:sum(band)/2})
    audit.positive_matrix(matrix,box+[band],f'panel-{index}:curvature')
    print('completed panel',index,'radius',audit.decimal_radius(),'leaves',audit.leaves,flush=True)

def main():
    import argparse,hashlib,platform
    from importlib.metadata import version
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--panels',type=int,default=27)
    parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if not 0<=args.panels<=27 or args.report.exists():
        parser.error('Use 0..27 panels and a fresh report path')
    with stage('parameter-rectangle',panels=args.panels):
        controls()
        # ell<=.027 in every polynomial depending on ell. Threshold
        # predicates are independent of ell, so their dummy unit interval
        # does not enter the derivative estimate.
        audit=RadiusAudit((*VARS,ell),PARAMS,(Q(3,5),Q(9,10)),shape_radii=(1,1,1,Q(27,1000)))
        with stage('uniform-threshold'):
            threshold(audit)
        path=ROOT/'certificates'/'unequal-three-fifths-ray.json'
        record=json.loads(path.read_text(encoding='utf-8'))
        assert record['S']=='3/5' and record['I']=='9/10'
        assert len(record['panels'])==27
        assert Q(record['panels'][0]['penalty'][0])==0
        assert Q(record['panels'][-1]['penalty'][1])==Q(27,1000)
        assert all(Q(a['penalty'][1])==Q(b['penalty'][0]) for a,b in zip(record['panels'],record['panels'][1:]))
        for index,p in enumerate(record['panels'][:args.panels]):
            with stage('uniform-ray-panel',index=index,total=args.panels):
                panel(audit,p,index)
        radius=audit.decimal_radius()
        files=[Path(__file__),Path(__file__).with_name('parameter_bernstein_margin.py'),
               Path(__file__).with_name('integer_bernstein_cover.py'),
               Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_unequal_jump_rectangle.py'),
               Path(__file__).with_name('check_unequal_three_fifths_threshold.py'),path]
        report={'status':'verified','scope':'threshold and full ray rectangle' if args.panels==27 else 'partial: threshold and initial panels only',
                'panels':args.panels,'radius':str(radius),
                'rectangle':{str(x):[str(c-radius),str(c+radius)] for x,c in CENTER.items()},
                'restrictions':audit.restrictions,'exclusion_leaves':audit.leaves,
                'python':platform.python_version(),'versions':{x:version(x) for x in ('sympy','numpy')},
                'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print('Report',args.report,'radius',radius,flush=True)

if __name__=='__main__':
    main()
