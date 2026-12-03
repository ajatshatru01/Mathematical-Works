"""Whole-ray Bernstein certificate, S=3/5 and I=9/10.

Numerical roots only choose rational boxes/trials. All accepted signs are exact.
"""
from functools import lru_cache
from check_intermediate_disappearance import sp,Q,d,f,g,s,q,v,unit,pieces
from check_symmetric_threshold_band import cover
from integer_bernstein_cover import coefficients

if not __debug__:
    raise RuntimeError('Certificate assertions require Python without -O')

ell=sp.Symbol('ell')
VARS=(d,f,g)
AXES=(*VARS,ell)
SS,II=Q(3,5),Q(9,10)

@lru_cache(maxsize=1)
def systems():
    rows={}
    _,A,B=next(x for x in pieces(-1,1,f) if x[0]=='++-+')
    for m,n in ((1,II),(II,1)):
        for cb,C,E in pieces(-1,d*d,g):
            if cb not in ('++--','++-+','++++'):
                continue
            K=((m+n)*q/3+n*(v-q/3)*int(cb=='++++')).subs(s,SS)
            T=(m*A+n*C).subs(s,SS)+2*ell*d*d
            B0=(m*B+n*E).subs(s,SS)
            rows[m,cb]=(K,T,B0)
    return rows

def explore():
    import numpy as np
    from scipy.optimize import minimize
    for key,(K,T,B) in systems().items():
        fun=sp.lambdify(AXES,K-B*B/T,'numpy')
        jac=sp.lambdify(AXES,[sp.diff(K-B*B/T,x) for x in VARS],'numpy')
        for lv in (0,.005,.01,.015,.02,.025,.026911928841284326):
            fit=minimize(lambda x:fun(*x,lv),[.85,.1,.1],jac=lambda x:np.asarray(jac(*x,lv)),bounds=[(.01,1),(0,1),(0,1)],tol=1e-12)
            print(key,lv,fit.fun,fit.x,flush=True)

def polynomial(expr):
    return sp.Poly(sp.expand(expr),*AXES)

@lru_cache(maxsize=1)
def curvature():
    _,T,B=systems()[1,'++-+']
    T,B=polynomial(T),polynomial(B)
    return [[
        -(2*B.diff(VARS[i])*B.diff(VARS[j])+2*B*B.diff(VARS[i]).diff(VARS[j]))*T*T
        +2*B*(B.diff(VARS[i])*T.diff(VARS[j])+B.diff(VARS[j])*T.diff(VARS[i]))*T
        +B*B*T.diff(VARS[i]).diff(VARS[j])*T-2*B*B*T.diff(VARS[i])*T.diff(VARS[j])
        for j in range(3)] for i in range(3)]

def make_panels():
    """Untrusted numerical hints converted to rational proof inputs."""
    _,T,B=systems()[1,'++-+']
    eq=[2*B.diff(x)*T-B*T.diff(x) for x in VARS]
    seed=(.98,.04,.03)
    cuts=[Q(i,1000) for i in range(28)]
    panels=[]
    for lo,hi in zip(cuts,cuts[1:]):
        roots=[]
        for lv in (lo,(lo+hi)/2,hi):
            root=sp.nsolve([p.subs(ell,lv) for p in eq],VARS,seed,prec=30)
            roots.append([Q(round(float(x)*10**8),10**8) for x in root])
            seed=root
        box=[(min(row[j] for row in roots)-Q(1,250),max(row[j] for row in roots)+Q(1,250)) for j in range(3)]
        panels.append({'penalty':[str(lo),str(hi)],'trial':list(map(str,roots[1])),
                       'box':[[str(a),str(b)] for a,b in box]})
    return panels

def verify_panel(panel):
    band=tuple(map(Q,panel['penalty']))
    box=[tuple(map(Q,row)) for row in panel['box']]
    point=dict(zip(VARS,map(Q,panel['trial'])))
    assert all(0<lo<hi<1 for lo,hi in box)
    assert all(lo<point[x]<hi for x,(lo,hi) in zip(VARS,box))
    K0,T0,B0=systems()[1,'++-+']
    Tw,Bw=T0.subs(point),B0.subs(point)
    # Rational trial is feasible throughout the panel; scale Bw/Tw is positive.
    assert Bw>0 and Tw.subs(ell,band[0])>0
    leaves=[]
    for key,(K,T,B) in systems().items():
        print('checking',list(map(str,band)),key,flush=True)
        gap=polynomial((K-K0)*T*Tw+Bw*Bw*T-B*B*Tw)
        tests=[gap,polynomial(T/2-d*B)]
        eq=sp.Matrix([2*B.diff(x)*T-B*T.diff(x) for x in VARS])
        if key==(1,'++-+'):
            center={**point,ell:sum(band)/2}
            W=eq.jacobian(VARS).subs(center).inv()
            tests += [polynomial(sign*p) for p in W*eq for sign in (-1,1)]
            region=[(Q(1,24),Q(1)),unit,unit,band]
            for j,(lo,hi) in enumerate(box):
                for part in ((region[j][0],lo),(hi,region[j][1])):
                    dom=region.copy();dom[j]=part
                    leaves.append(cover(tests,dom))
                region[j]=(lo,hi)
        else:
            # At a chamber interface the physical loss is C1, so these
            # stationarity tests are still necessary, including d=1.
            tests += [polynomial(sign*p) for p in eq for sign in (-1,1)]
            leaves.append(cover(tests,[(Q(1,24),Q(1)),unit,unit,band]))
    # Strict convexity of the optimized loss throughout the surviving box.
    mat=curvature()
    print('checking curvature',list(map(str,band)),flush=True)
    center={**point,ell:sum(band)/2}
    evaluated=sp.Matrix([[p.eval(center) for p in row] for row in mat])
    low,diag=evaluated.LDLdecomposition(hermitian=False)
    # A small rational congruence avoids huge denominators. Its entries are
    # hints only: all inequalities below are certified again with this W.
    W=low.inv().applyfunc(lambda z:Q(round(float(z)*10000),10000))
    assert W.det()!=0
    # Bound congruent Hessian entries, retaining their positive common T^3.
    bounds={}
    for i in range(3):
        for j in range(i,3):
            p=sum((mat[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),polynomial(0))
            arr,scale=coefficients(p,box+[band],with_scale=True)
            bounds[i,j]=Q(int(arr.min() if i==j else abs(arr).max()),scale)
    assert all(bounds[i,i]>0 for i in range(3))
    assert all(4*bounds[i,j]**2<bounds[i,i]*bounds[j,j] for i in range(3) for j in range(i+1,3))
    print('panel',list(map(str,band)),'exclusion leaves',sum(leaves),'strict convexity',flush=True)
    return sum(leaves)

def preconditions(record,threshold_record):
    """Validate the claimed ray and its compact domain, not just sample boxes."""
    assert record['S']==str(SS) and record['I']==str(II)
    panels=record['panels']
    assert panels and Q(panels[0]['penalty'][0])==0
    assert all(Q(p['penalty'][0])<Q(p['penalty'][1]) for p in panels)
    assert all(Q(a['penalty'][1])==Q(b['penalty'][0]) for a,b in zip(panels,panels[1:]))
    assert Q(panels[-1]['penalty'][1])>=Q(threshold_record['enclosure'][1])
    # Threshold scale rho=(K-Iv)/B. Interference rho*d exceeds 1/2.
    K,T,B=systems()[1,'++-+']
    debt=K-II*v.subs(s,SS)
    threshold_box=[tuple(map(Q,p)) for p in threshold_record['box']]
    cover([sp.Poly(debt*d-B/2,*VARS)],threshold_box)
    # Scalar upper bound for both squared weights is strictly below twelve.
    assert 3*v.subs(s,SS)/(1-SS)<Q(11,13)**2
    # Thus monotonicity gives d=t/rho>1/24 at all subthreshold winners.

def negative_controls(record,threshold_record):
    from copy import deepcopy
    bad=deepcopy(record)
    bad['panels']=bad['panels'][1:]
    try:
        preconditions(bad,threshold_record)
    except AssertionError:
        pass
    else:
        raise AssertionError('Accepted a gap in the claimed ray cover')
    # Deliberately false global lower bound: axis optimal at lambda=1/100.
    # Refuted by a feasible rational shape, with exact scale minimization.
    K,T,B=systems()[1,'++-+']
    at={d:Q(19,20),f:Q(9,100),g:Q(3,50),ell:Q(1,100)}
    gap=polynomial((K-II*v.subs(s,SS))*T-B*B)
    assert gap.eval(at)<0
    # The actual Bernstein checker must reject this false positivity claim
    # on a neighborhood of the counterexample, without a depth escape.
    small=[(at[x]-Q(1,10**6),at[x]+Q(1,10**6)) for x in AXES]
    try:
        cover([gap],small)
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted false axis-optimal claim')
    print('Rejected missing coverage and false global axis optimum',flush=True)

def independent_integration():
    from exact_phase_certificates import exact_F
    rho,dv,fv,gv,lv=Q(1,10),Q(4,5),Q(1,3),Q(2,5),Q(1,100)
    at={d:dv,f:fv,g:gv,ell:lv}
    first=exact_F(SS,rho,-rho*dv,rho*dv*fv)
    for (m,code),(K,T,B) in systems().items():
        bias=(rho*dv*(1-dv)*gv if code=='++--' else
              rho*dv*(1-dv+dv*gv) if code=='++-+' else
              (1-SS)/2*(1-rho*dv*dv+rho*dv))
        weak=exact_F(SS,rho*dv*dv,-rho*dv,bias)
        n=II if m==1 else 1
        assert m*first+n*weak+2*lv*rho*rho*dv*dv==(K-2*rho*B+rho*rho*T).subs(at)
    print('Independent direct integration: six oriented chamber charts passed',flush=True)

if __name__=='__main__':
    import sys,json
    from pathlib import Path
    path=Path(__file__).resolve().parents[1]/'certificates'/'unequal-three-fifths-ray.json'
    if '--explore' in sys.argv:
        explore()
    elif '--generate' in sys.argv:
        path.write_text(json.dumps({'S':str(SS),'I':str(II),'panels':make_panels()},indent=2)+'\n',encoding='utf-8')
    else:
        record=json.loads(path.read_text(encoding='utf-8'))
        from check_unequal_three_fifths_threshold import replay
        threshold_record=replay(verbose=False)
        preconditions(record,threshold_record)
        negative_controls(record,threshold_record)
        independent_integration()
        if '--preflight' not in sys.argv:
            counts=[verify_panel(panel) for panel in
                    (record['panels'][:1] if '--first' in sys.argv else record['panels'])]
            print('Verified panels',len(counts),'total exclusion leaves',sum(counts),flush=True)
            if '--report' in sys.argv:
                import hashlib,platform
                from importlib.metadata import version
                files=[path,Path(__file__),Path(__file__).with_name('integer_bernstein_cover.py'),
                       Path(__file__).with_name('check_symmetric_threshold_band.py'),
                       Path(__file__).with_name('check_intermediate_disappearance.py'),
                       Path(__file__).with_name('check_unequal_three_fifths_threshold.py')]
                report={'status':'verified','scope':'whole subthreshold ray' if len(counts)==len(record['panels']) else 'first panel only',
                        'S':str(SS),'I':str(II),'panel_exclusion_leaves':counts,'total_exclusion_leaves':sum(counts),
                        'python':platform.python_version(),'versions':{x:version(x) for x in ('sympy','numpy','scipy')},
                        'core_input_hashes':{p.relative_to(path.parents[1]).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
                        'note':'Core hashes only, not a standalone export manifest. Threshold proof replayed; negative controls and independent integration passed.'}
                out=path.with_name('unequal-three-fifths-ray-replay.json')
                if out.exists():
                    raise FileExistsError('Preserve the existing replay; choose a new record for later audits')
                out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
