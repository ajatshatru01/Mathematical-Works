"""Fresh generic rational-point certificate; unresolved cases use exact fallback.

Numerical roots propose rational boxes only. A successful result proves one
stationary root and excludes every competitor in all six ordered charts.
"""
import argparse,json,sys,hashlib,platform
from pathlib import Path
import numpy as np
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import Q,s,d,f,g,v,q,unit,pieces,a,b,chamber_moment
from check_unequal_low_exchange import outside_boxes
from check_unequal_low_exchange_preconditioned import observable_cover,controls
from integer_bernstein_cover import coefficients
from progress_log import stage
VARS=(d,f,g)

def root_box(equations,variables,center,radius):
    at=dict(zip(variables,center));J=sp.Matrix([[p.diff(x).eval(at) for x in variables] for p in equations])
    proposal=np.linalg.inv(np.array(J,dtype=float))
    W=sp.Matrix([[Q(round(float(x)*10**8),10**8) for x in row] for row in proposal]);assert W.det()!=0
    residual=W*sp.Matrix([p.eval(at) for p in equations]);box=[(x-radius,x+radius) for x in center]
    ratios=[]
    for i in range(len(variables)):
        slope=Q(0)
        for j,x in enumerate(variables):
            p=sp.Poly(int(i==j),*variables)-sum((equations[k].diff(x)*W[i,k] for k in range(len(variables))),sp.Poly(0,*variables))
            coeff,scale=coefficients(p,box,with_scale=True);slope+=Q(int(abs(coeff).max()),scale)
        ratio=abs(residual[i])/radius+slope
        if ratio>=1:raise ValueError('Root cube contraction failed')
        ratios.append(str(ratio))
    return box,ratios

def certify(S,I,penalty,data=None):
    if not (0<S<1 and I>0 and penalty>0):raise ValueError('Invalid domain')
    controls();sub={s:S,importance:I,ell:penalty};variance=v.subs(s,S);axis=min(Q(1),I)*variance
    rows={key:tuple(sp.Poly(p.as_expr().subs(sub),*VARS) for p in row) for key,row in systems().items()}
    candidates=[]
    if data is None:
        for key,(K,T,B) in rows.items():
            active=VARS[:2] if key[1]=='++++' else VARS
            eq=[sp.Poly((2*B.diff(x)*T-B*T.diff(x)).as_expr(),*active) for x in active]
            with stage('point-root-proposals',orientation=key[0],chamber=key[1]):
                for seed in ((.95,.25,.25),(.55,.4,.85),(.8,.1,.2),(.999,.57,.57),(.999,.2,.2)):
                    try:
                        root=sp.nsolve([p.as_expr() for p in eq],active,seed[:len(active)],prec=60,tol=sp.Float('1e-50'),maxsteps=60)
                        center=[Q(sp.floor(x*10**40),10**40) for x in root]
                    except (ValueError,ZeroDivisionError,TypeError):continue
                    if not all(0<x<1 for x in center):continue
                    at=dict(zip(active,center));tt,bb=T.as_expr().subs(at),B.as_expr().subs(at)
                    if tt.free_symbols or bb.free_symbols:raise ValueError('Unsubstituted shape')
                    if tt<=0 or bb<=0:continue
                    if key[1]=='++++' and (1-S)*(tt-bb*center[0]**2+bb*center[0])-2*bb*center[0]<0:continue
                    trial=K.as_expr()-bb*bb/tt
                    if trial>=axis:continue
                    candidates.append((trial,key,center,eq))
        if not candidates:raise ValueError('No certified sub-axis trial proposed; exact fallback required')
        trial,key,center,eq=min(candidates,key=lambda z:z[0])
        active=VARS[:len(center)]
        for denominator in (100,1000,10000,100000,1000000):
            radius=Q(1,denominator)
            if not all(radius<x<1-radius for x in center):continue
            try:box,ratios=root_box(eq,active,center,radius);break
            except ValueError:continue
        else:raise ValueError('No contracting cube proposed; exact fallback required')
        data={'key':[key[0],key[1]],'center':list(map(str,center)),'radius':str(radius)}
    else:
        key=tuple(data['key']);center=list(map(Q,data['center']));radius=Q(data['radius']);active=VARS[:len(center)]
        K,T,B=rows[key];eq=[sp.Poly((2*B.diff(x)*T-B*T.diff(x)).as_expr(),*active) for x in active]
        box,ratios=root_box(eq,active,center,radius);at=dict(zip(active,center))
        trial=sp.cancel(K.as_expr()-B.as_expr().subs(at)**2/T.as_expr().subs(at))
    assert trial<axis and all(0<lo<hi<1 for lo,hi in box)
    # Deliberately false displaced root must fail contraction.
    bad=center.copy();bad[0]+=Q(1,20)
    try:root_box(eq,active,bad,Q(1,10**8))
    except (ValueError,np.linalg.LinAlgError):pass
    else:raise AssertionError('False displaced root accepted')
    signal_upper=Q(2)
    while (1-S)*(signal_upper-1)**2<=3*variance*(signal_upper+1)**2:signal_upper*=2
    signal_lower=Q(1,2)
    while axis*(1-signal_lower)**2<=trial:signal_lower/=2
    dmin=Q(1,2)
    while dmin*dmin*signal_upper>=signal_lower:dmin/=2
    assert dmin<box[0][0]
    count=0;per_chart=[]
    for chart,(K,T,B) in rows.items():
        with stage('point-global-exclusion',orientation=chart[0],chamber=chart[1]):
            tests=[(K-trial)*T-B*B,-B,-T,signal_lower*T-sp.Poly(d,*VARS)*B]
            active2=VARS[:2] if chart[1]=='++++' else VARS
            equations=[2*B.diff(x)*T-B*T.diff(x) for x in active2]
            tests += [sign*p for p in equations for sign in (-1,1)]
            anchor={d:center[0],f:center[1],g:center[2] if len(center)==3 else Q(1)}
            J=sp.Matrix([[p.diff(x).eval(anchor) for x in active2] for p in equations])
            if J.det()!=0:
                W=J.inv().applyfunc(lambda x:Q(round(float(x)*10**6),10**6))
                tests += [sign*sum((equations[j]*W[i,j] for j in range(len(active2))),sp.Poly(0,*VARS)) for i in range(len(active2)) for sign in (-1,1)]
            _,As,Bs=next(p for p in pieces(-1,1,f) if p[0]=='++-+')
            _,Aw,Bw=next(p for p in pieces(-1,d*d,g) if p[0]==chart[1])
            diff=sp.Poly((variance-(1-S)/3) if chart[1]=='++++' else 0,*VARS)*T*T
            diff+=B*B*sp.Poly((Aw-As).subs(s,S),*VARS)-2*B*T*sp.Poly((Bw-Bs).subs(s,S),*VARS)
            tests.append((I-1)*(-diff if chart[0] else diff))
            if chart[1]=='++++':tests.append(sp.Poly(d,*VARS)*B-Q(1-S,2)*(T-B*sp.Poly(d*d,*VARS)+B*sp.Poly(d,*VARS)))
            domain=[(dmin,Q(1)),unit,unit]
            kept=box if len(box)==3 else box+[unit]
            regions=outside_boxes(domain,[kept]) if chart==key else [domain]
            leaves=0
            for j,region in enumerate(regions):
                print('EXCLUDE',chart,'slab',j+1,'of',len(regions),flush=True)
                leaves+=observable_cover(tests,region,depth_limit=60)
            count+=leaves;per_chart.append({'key':list(chart),'leaves':leaves})
            print('PASSED global chart',chart,'leaves',leaves,flush=True)
    # Affine box feasibility must hold uniformly, not just at its proposed center.
    if key[1]=='++++':
        K,T,B=rows[key];feasible=(1-S)*(T-B*sp.Poly(d*d,*VARS)+B*sp.Poly(d,*VARS))-2*B*sp.Poly(d,*VARS)
        observable_cover([sp.Poly(feasible.as_expr(),*active)],box)
    return {'status':'verified','scope':'unrestricted global rational-point certificate with one isolated sign orbit',
            'parameters':list(map(str,(S,I,penalty))),'proof_inputs':data,'contraction_ratios':ratios,
            'shape_root':{'variables':list(map(str,active)),'equations':[str(p.as_expr()) for p in eq],
                          'box':[[str(a),str(b)] for a,b in box]},
            'minimum_loss_expression':str(rows[key][0].as_expr()-rows[key][2].as_expr()**2/rows[key][1].as_expr()),
            'scale_expression':str(rows[key][2].as_expr()/rows[key][1].as_expr()),
            'signal_bounds':[str(signal_lower),str(signal_upper)],'ratio_lower_bound':str(dmin),
            'feasible_trial_loss':str(trial),'axis_loss':str(axis),'configurations':2,
            'strong_feature':1+key[0],'physical_chambers':['++-+',key[1]] if key[0]==0 else [key[1],'++-+'],
            'exclusion_leaves':count,'per_chart':per_chart,'false_root_rejected':True,'false_axis_claim_rejected':bool(trial<axis)}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('S','I','penalty'):p.add_argument(x)
    p.add_argument('--input',type=Path);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('generic-certified-point'):
        result=certify(*map(Q,(args.S,args.I,args.penalty)),json.loads(args.input.read_text())['proof_inputs'] if args.input else None)
        result.update(python=platform.python_version(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED generic global point',args.report,flush=True)
