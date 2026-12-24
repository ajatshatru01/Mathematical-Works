"""Fresh exact global exclusion for proposed ties and weak activation seams.

Inputs are rational parameters and proposed root boxes only. No previous
global-optimality flag, phase count or exclusion certificate is consumed.
Successful verification excludes every competitor in all six ordered charts.
"""
import argparse,json,sys,hashlib,platform
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import s,d,f,g,v,unit,pieces
from check_unequal_internal_exchange import contraction,interval
from check_unequal_transition_bands import uniform_root,bounds,controls as contraction_controls
from check_unequal_low_exchange import outside_boxes
from check_unequal_low_exchange_preconditioned import observable_cover,controls as cover_controls
from progress_log import stage,emit
Q=sp.Rational;SHAPE=(d,f,g);AXES=(*SHAPE,ell)


def certify(data,checkpoint):
    assert set(data)=={'S','I','kind','center','radius','branches'}
    S,I=Q(data['S']),Q(data['I']);kind=data['kind'];assert 0<S<1 and I>0 and kind in ('tie','interface')
    center=list(map(Q,data['center']));radius=Q(data['radius']);assert radius>0 and center[-1]>radius
    band=(center[-1]-radius,center[-1]+radius);variance=v.subs(s,S);axis=min(Q(1),I)*variance
    cover_controls();contraction_controls()
    pp=lambda x:sp.Poly(x,*AXES)
    rows={key:tuple(pp(p.as_expr().subs({s:S,importance:I})) for p in row) for key,row in systems().items()}
    branches=[];offset=0
    assert len(data['branches'])==2
    for proposal in data['branches']:
        assert set(proposal)=={'orientation','weak_chamber','box'}
        key=(proposal['orientation'],proposal['weak_chamber']);assert key in rows
        active=SHAPE[:2] if key[1]=='++++' else SHAPE
        K,T,B=rows[key];eq=[2*B.diff(x)*T-B*T.diff(x) for x in active]
        if kind=='tie':point=center[offset:offset+len(active)];offset+=len(active)
        else:point=([*center[:2],Q(1)] if len(active)==3 else center[:2])
        box=[tuple(map(Q,p)) for p in proposal['box']];assert len(box)==len(active)
        with stage('event-local-uniqueness',orientation=key[0],chamber=key[1]):
            ratio,derivative,inner=uniform_root(eq,active,ell,point,box,band)
        assert all(lo<hi for lo,hi in inner)
        if kind=='tie':assert all(0<lo<hi<1 for lo,hi in inner)
        else:assert all(0<lo<hi<1 for lo,hi in inner[:2])
        branches.append({'key':key,'active':active,'point':point,'box':inner,'eq':eq,
                         'ratio':str(ratio),'derivative':derivative,'K':K,'T':T,'B':B})
    direction=None
    if kind=='tie':
        assert len(center)==offset+1
        variables=(*sp.symbols('event_x0:'+str(offset)),ell);joint=[];jrows=[];offset=0
        for branch in branches:
            n=len(branch['active']);sub=dict(zip(branch['active'],variables[offset:offset+n]));offset+=n
            joint += [sp.Poly(p.as_expr().subs(sub),*variables) for p in branch['eq']]
            jrows.append([sp.Poly(branch[k].as_expr().subs(sub),*variables) for k in ('K','T','B')])
        K0,T0,B0=jrows[0];K1,T1,B1=jrows[1]
        joint.append((K0-K1)*T0*T1-B0*B0*T1+B1*B1*T0)
        # Distinct magnitude ratios ensure different physical sign orbits.
        n0=len(branches[0]['active'])
        if branches[0]['key'][0]==branches[1]['key'][0]:assert abs(center[0]-center[n0])>2*radius
        else:assert center[0]+radius<1 and center[n0]+radius<1
    else:
        assert len(center)==3
        assert branches[0]['key'][1]=='++-+' and branches[1]['key']==(branches[0]['key'][0],'++++')
        variables=(d,f,ell);joint=[sp.Poly(p.as_expr().subs(g,1),*variables) for p in branches[0]['eq']]
        branch=branches[0];weak_importance=I if branch['key'][0]==0 else Q(1)
        W=pp((1-S)/2)*(branch['T']-branch['B']*pp(d*d)+branch['B']*pp(d))-branch['B']*pp(d)
        assert sp.Poly((branch['eq'][2]-2*weak_importance*pp(d*d)*W).as_expr().subs(g,1),*variables).is_zero
        jrows=[[sp.Poly(branch[k].as_expr().subs(g,1),*variables) for k in ('K','T','B')]]
    with stage('event-exact-joint-root',kind=kind):root_ratio=contraction(joint,center,radius)
    bad=center.copy();bad[-1]+=Q(1,10**6)
    try:contraction(joint,bad,radius)
    except ValueError:pass
    else:raise AssertionError('False displaced event root accepted')
    for K,T,B in jrows:
        assert interval(T,center,radius)[0]>0 and interval(B,center,radius)[0]>0
        assert interval((K-axis)*T-B*B,center,radius)[1]<0
    if kind=='tie':
        offset=0
        for branch,(K,T,B) in zip(branches,jrows):
            dd=sp.Poly(variables[offset],*variables);offset+=len(branch['active'])
            if branch['key'][1]=='++++':
                # Fully active weak roots must actually satisfy their corner
                # constraint. A tie on the seam needs a separate interface test.
                feasible=(1-S)*(T-B*dd*dd+B*dd)-2*B*dd
                assert interval(feasible,center,radius)[0]>0
        n0=len(branches[0]['active'])
        difference=sp.Poly(variables[0],*variables)*B0*T1-sp.Poly(variables[n0],*variables)*B1*T0
        lo,hi=interval(difference,center,radius)
        if lo>0:direction={'before_branch':0,'after_branch':1,'interference_order':'branch 0 > branch 1'}
        elif hi<0:direction={'before_branch':1,'after_branch':0,'interference_order':'branch 1 > branch 0'}
        else:raise ValueError('Interference separation not certified')
    else:
        common,aff=branches
        assert common['derivative'] is not None and aff['derivative'] is not None
        gg=common['derivative'][2]
        W=pp((1-S)/2)*(aff['T']-aff['B']*pp(d*d)+aff['B']*pp(d))-aff['B']*pp(d)
        gens=(d,f,ell);dom=aff['box']+[band]
        directional=bounds(sp.Poly(W.diff(ell).as_expr(),*gens),dom)
        for x,derivative in zip((d,f),aff['derivative']):
            partial=bounds(sp.Poly(W.diff(x).as_expr(),*gens),dom)
            products=[a*b for a in partial for b in derivative]
            directional=(directional[0]+min(products),directional[1]+max(products))
        if gg[0]>0 and directional[0]>0:direction={'before_branch':0,'after_branch':1,'crossing':'common to affine'}
        elif gg[1]<0 and directional[1]<0:direction={'before_branch':1,'after_branch':0,'crossing':'affine to common'}
        else:raise ValueError('Compatible chamber crossing directions not certified')
    # Each joint root is inside the separately unique stationary neighborhood.
    offset=0
    for branch in branches:
        point=branch['point']
        assert all(lo<p-radius<p+radius<hi for p,(lo,hi) in zip(point,branch['box']))
        if kind=='tie':offset+=len(point)
    # A feasible fixed physical trial at the upper penalty bounds every global
    # minimum throughout the band; decreasing penalty only lowers its loss.
    trials=[]
    for branch in branches:
        at={**dict(zip(branch['active'],branch['point'])),ell:band[1]}
        K,T,B=[branch[k].as_expr().subs(at) for k in ('K','T','B')]
        assert not any(z.free_symbols for z in (K,T,B)) and T>0 and B>0
        dd=branch['point'][0]
        if branch['key'][1]=='++++' and (1-S)*(T-B*dd*dd+B*dd)-2*B*dd<0:continue
        trials.append(K-B*B/T)
    assert trials;upper=min(trials);assert upper<axis
    signal_upper=Q(2)
    while (1-S)*(signal_upper-1)**2<=3*variance*(signal_upper+1)**2:signal_upper*=2
    signal_lower=Q(1,2)
    while axis*(1-signal_lower)**2<=upper:signal_lower/=2
    dmin=Q(1,2)
    while dmin*dmin*signal_upper>=signal_lower:dmin/=2
    per_chart=[]
    for chart,(K,T,B) in rows.items():
        with stage('event-fresh-global-chart',orientation=chart[0],chamber=chart[1],completed=len(per_chart),total=6):
            tests=[(K-upper)*T-B*B,-B,-T,signal_lower*T-pp(d)*B]
            active=SHAPE[:2] if chart[1]=='++++' else SHAPE
            equations=[2*B.diff(x)*T-B*T.diff(x) for x in active]
            tests += [sign*p for p in equations for sign in (-1,1)]
            for branch in branches:
                point=branch['point']+[Q(1)]*(3-len(branch['point']))
                at={**dict(zip(SHAPE,point)),ell:center[-1]}
                J=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in equations])
                if J.det()!=0:
                    W=J.inv().applyfunc(lambda x:Q(round(float(x)*10**6),10**6))
                    tests += [sign*sum((equations[j]*W[i,j] for j in range(len(active))),pp(0))
                              for i in range(len(active)) for sign in (-1,1)]
            _,As,Bs=next(p for p in pieces(-1,1,f) if p[0]=='++-+')
            _,Aw,Bw=next(p for p in pieces(-1,d*d,g) if p[0]==chart[1])
            diff=pp(variance-(1-S)/3 if chart[1]=='++++' else 0)*T*T
            diff+=B*B*pp((Aw-As).subs(s,S))-2*B*T*pp((Bw-Bs).subs(s,S))
            tests.append((I-1)*(-diff if chart[0] else diff))
            if chart[1]=='++++':tests.append(pp(d)*B-pp((1-S)/2)*(T-B*pp(d*d)+B*pp(d)))
            kept=[b['box']+([unit] if len(b['box'])==2 else []) for b in branches if b['key']==chart]
            domain=[(dmin,Q(1)),unit,unit,band];regions=outside_boxes(domain,kept)
            leaves=0
            for index,region in enumerate(regions,1):
                print('EXCLUDE',chart,'slab',index,'of',len(regions),flush=True)
                leaves+=observable_cover(tests,region,depth_limit=80)
            per_chart.append({'chart':list(chart),'leaves':leaves})
            checkpoint.write_text(json.dumps({'status':'partial','completed_charts':per_chart,'total_charts':6},indent=2)+'\n')
            print('PASSED fresh chart',chart,'leaves',leaves,flush=True)
    return {'status':'verified fresh global event certificate','kind':kind,'parameters':[str(S),str(I)],
            'scope':'Fresh six-chart global exclusion at the exact isolated event; no earlier global certificate used',
            'proof_inputs':data,'root_variables':list(map(str,variables)),'root_equations':[str(p.as_expr()) for p in joint],
            'root_contraction_ratio':str(root_ratio),'penalty_band':list(map(str,band)),
            'local_uniqueness':[{'chart':list(b['key']),'box':[[str(a),str(c)] for a,c in b['box']],'ratio':b['ratio']} for b in branches],
            'axis_loss':str(axis),'feasible_trial_upper_bound':str(upper),
            'signal_bounds':[str(signal_lower),str(signal_upper)],'ratio_lower_bound':str(dmin),
            'per_chart':per_chart,'exclusion_leaves':sum(r['leaves'] for r in per_chart),
            'nonaxis_orbits':2 if kind=='tie' else 1,'configurations':4 if kind=='tie' else 2,
            'local_transition':direction,
            'false_event_root_rejected':True,'false_Bernstein_sign_rejected':True,'false_uniform_band_rejected':True}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('fresh-generic-event-certificate'):
        result=certify(json.loads(args.input.read_text()),args.checkpoint)
        files=[Path(__file__),ROOT/'experiments/check_unequal_parameter_rectangle.py',ROOT/'experiments/check_intermediate_disappearance.py',
               ROOT/'experiments/check_unequal_internal_exchange.py',ROOT/'experiments/check_unequal_transition_bands.py',
               ROOT/'experiments/check_unequal_low_exchange.py',ROOT/'experiments/check_unequal_low_exchange_preconditioned.py',
               ROOT/'experiments/integer_bernstein_cover.py',ROOT/'experiments/check_symmetric_threshold_band.py']
        result.update(python=platform.python_version(),sympy=sp.__version__,
                      source_hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED FRESH GLOBAL EVENT',args.report,flush=True)
