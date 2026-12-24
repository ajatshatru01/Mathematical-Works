"""Independently replay physical roots and identify inverse-selector roots.

Global exclusions are inherited from pinned independent replay bundles.
Root identity follows from exact reconstruction-box containment and uniqueness,
not from overlapping decimal approximations.
"""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from interval_stationary_replay import verify as physical_root_verify
from check_unequal_stationary_maps import maps,s,d,f,g,w,L
from check_unequal_internal_exchange import contraction,interval
from exact_root_input import encode
from progress_log import stage
Q=sp.Rational

def reconcile(stem,suite):
    path=ROOT/'certificates'/f'{stem}-root-box.json';cert=json.loads(path.read_text())
    bundle=json.loads((ROOT/'certificates'/f'{stem}-bundle-v1.json').read_text())
    for item in bundle['files']:assert hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256'],item['path']
    params=cert['parameters'];S,I,penalty=[Q(params[n]) for n in ('S','I','lambda')]
    source=next(row for row in suite['results'] if row['params']==list(map(str,(S,I,penalty))))
    replay_path=ROOT/'experiments/output'/source['report']
    assert hashlib.sha256(replay_path.read_bytes()).hexdigest()==source['report_sha256']
    assert source['global_optimality_verified']
    with stage('independent-original-root-replay',case=stem):physical=physical_root_verify(cert)
    box=[tuple(map(Q,pair)) for pair in cert['box']];a,t,b,e=[(lo+hi)/2 for lo,hi in box]
    orientation=1 if a<t else 0;rho=t*t/a if orientation else a;dd=a/t if orientation else t/a
    bs,bw=(e,b) if orientation else (b,e);code=cert['chambers'][0 if orientation else 1]
    seed=[dd,bs/t]
    if code!='++++':seed.append((bw/t)/(1-dd) if code=='++--' else (bw/t-1+dd)/dd)
    active=(d,f) if code=='++++' else (d,f,g)
    m=I if orientation else Q(1);wn=1/I if orientation else I;ln=penalty/m
    data=maps(code);sub={s:S,w:wn,L:ln}
    fw=data['Us']-w*d*d*data['Uw']
    fl=2*data['N']*d*d*L-data['D']*(data['B1']+w*data['B2'])+data['N']*(data['A1']+w*data['A2'])
    expressions=([data['E']] if code!='++++' else [])+[fw,fl]
    equations=[sp.Poly(sp.fraction(sp.cancel(expr.subs(sub)))[0],*active).monic() for expr in expressions]
    with stage('fresh-inverse-root-identification',case=stem):
        proposal=sp.nsolve([p.as_expr() for p in equations],active,[x.evalf(80) for x in seed],prec=80,maxsteps=60,tol=sp.Float('1e-65'))
        center=[sp.floor(x*10**45)/sp.Integer(10**45) for x in proposal];radius=Q(1,10**25)
        ratio=contraction(equations,center,radius)
        assert all(0<x-radius<x+radius<1 for x in center)
        rr=sp.cancel((data['N']/data['D']).subs(sub));tt=rr*d
        strong=rr;weak=rr*d*d;bias_strong=tt*f
        bias_weak=(1-S)*(1-weak+tt)/2 if code=='++++' else tt*((1-d)*g if code=='++--' else 1-d+d*g)
        restored=[weak if orientation else strong,tt,bias_weak if orientation else bias_strong,bias_strong if orientation else bias_weak]
        enclosures=[]
        for expr,(lo,hi) in zip(restored,box):
            n,den=sp.fraction(sp.cancel(expr));dl,du=interval(sp.Poly(den,*active),center,radius)
            if du<0:n,den=-n,-den;dl,du=-du,-dl
            assert dl>0
            nl,nu=interval(sp.Poly(n,*active),center,radius);vals=[nl/dl,nl/du,nu/dl,nu/du]
            lower,upper=min(vals),max(vals);assert lo<lower<=upper<hi
            enclosures.append([str(lower),str(upper)])
        wrong=sp.Poly(sp.fraction(sp.cancel(fl.subs({**sub,L:ln+Q(1,1000)})))[0],*active)
        lo,hi=interval(wrong,center,radius);assert lo>0 or hi<0
    count=4 if I==1 else 2
    assert count==source['weight_configurations']
    return {'case':stem,'parameters':list(map(str,(S,I,penalty))),'physical_chambers':cert['chambers'],
        'strong_feature':orientation+1,'configurations':count,'simultaneous_sign_orbits':count//2,
        'physical_root_replayed':physical,'inverse_equations':list(map(encode,equations)),
        'inverse_root_box':[[str(x-radius),str(x+radius)] for x in center],'contraction_ratio':str(ratio),
        'physical_reconstruction_inside_independent_unique_box':enclosures,'wrong_penalty_rejected':True,
        'global_exclusion_source':{'bundle':f'certificates/{stem}-bundle-v1.json','replay_sha256':source['report_sha256'],
        'scope':'Previously independently replayed global exclusion, not recomputed here'},'source_root_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/independent-fixed-root-reconciliation-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    suite=json.loads((ROOT/'certificates/global-suite-replay.json').read_text());records=[]
    for stem in ('asymmetric-fifth','third-3987','unequal-four-fifths'):
        records.append(reconcile(stem,suite));print('RECONCILED',stem,flush=True)
    output.write_text(json.dumps({'status':'verified independent root reconciliation','records':records,
       'scope':'Fresh original-objective roots matched to fresh inverse roots by exact containment. Global exclusion inherited from hash-checked independent replays.',
       'source_hashes':{str(p.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'solver/interval_stationary_replay.py',ROOT/'experiments/check_unequal_stationary_maps.py']}},indent=2)+'\n')
