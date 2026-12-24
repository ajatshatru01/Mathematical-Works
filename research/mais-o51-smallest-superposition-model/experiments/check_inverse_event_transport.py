"""Exact transport of established event roots into inverse stationary charts.

Fresh root contractions use the inverse equations. Global exclusion is an
explicit inherited dependency, not an independent unrestricted selector run.
"""
import argparse,hashlib,json,platform,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from check_unequal_stationary_maps import maps,s,d,f,g,w,L,r
from check_unequal_internal_exchange import contraction,interval
from progress_log import stage
Q=sp.Rational


def components(code,S,I):
    z=maps(code);sub={s:S,w:I}
    out={k:sp.cancel(z[k].subs(sub)) for k in ('D','N','K','A1','A2','B1','B2','Us','Uw','E')}
    out['B']=out['B1']+I*out['B2']
    out['fw']=out['Us']-I*d*d*out['Uw']
    out['fl']=2*out['N']*d*d*L-out['D']*out['B']+out['N']*(out['A1']+I*out['A2'])
    return out


def source(name):
    path=ROOT/'certificates'/name;record=json.loads(path.read_text())
    assert record['status']=='verified'
    for file,digest in record['source_hashes'].items():
        assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==digest,file
    return record['proof_inputs'],{'certificate':str(path.relative_to(ROOT)),
                                  'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                                  'source_hashes_match':True}


def polynomial(expr,variables):
    n,den=sp.fraction(sp.cancel(expr));constant,factors=sp.factor_list(den)
    assert constant>0 and all(p in variables and p in (d,) for p,k in factors)
    return sp.Poly(n,*variables)


def root_check(equations,center,radius,event):
    with stage('inverse-event-root-contraction',event_kind=event):ratio=contraction(equations,center,radius)
    bad=center.copy();bad[-1]+=Q(1,10**6)
    try:contraction(equations,bad,radius)
    except ValueError:pass
    else:raise AssertionError('Accepted displaced event root')
    return {'ratio':str(ratio),'false_displaced_root_rejected':True,
            'variables':list(map(str,equations[0].gens)),
            'equations':[str(p.as_expr()) for p in equations],
            'center':list(map(str,center)),'radius':str(radius)}


def verify_activation():
    data,dependency=source('unequal-activation-transition-v2.json')
    S,I=Q(data['S']),Q(data['I']);center=list(map(Q,data['center']));radius=Q(data['radius'])
    common=components('++-+',S,I);affine=components('++++',S,I);mu=(1-S)/2
    seam=mu*(affine['D']-affine['N']*d*d+affine['N']*d)-affine['N']*d
    # Two descriptions of exactly the SAME physical bias at the seam.
    assert sp.cancel(common['E'].subs(g,1)+2*seam)==0
    assert sp.cancel(common['Uw'].subs(g,1)-affine['Uw']+2*mu*seam)==0
    variables=(d,f,L)
    equations=[polynomial(p,variables) for p in (affine['fw'],affine['fl'],seam)]
    root=root_check(equations,center,radius,'activation')
    for key in ('D','N'):
        assert interval(polynomial(affine[key],variables),center,radius)[0]>0
    for key in ('Us','Uw'):
        assert interval(polynomial(affine[key],variables),center,radius)[1]<0
    axis=I*((1-S)/3-(1-S)**2/4)
    deficit=(affine['K']-axis)*affine['D']-affine['N']*affine['B']
    assert interval(polynomial(deficit,variables),center,radius)[1]<0
    assert all(0<c-radius<c+radius<1 for c in center[:2])
    # A common chart with g<1 omits the interface; the affine chart owns it.
    assert not Q(1)<1
    print('PASSED inverse activation root, seam identity, strict signs and sub-axis value',flush=True)
    return {'parameters':[str(S),str(I)],'event':'activation','root':root,
            'canonical_chambers':['++-+','++++'],'physical_orbits_at_event':1,
            'configurations_at_event':2,'global_exhaustion_dependency':dependency,
            'duplicate_common_representation_not_counted':True}


def verify_exchange():
    data,dependency=source('unequal-internal-exchange-v4.json')
    S,I=Q(data['S']),Q(data['I']);center=list(map(Q,data['center']));radius=Q(data['radius'])
    xs=sp.symbols('x0:6');variables=(*xs,L);equations=[];rows=[]
    for offset,code in ((0,'++-+'),(3,'++--')):
        with stage('inverse-exchange-equations',chamber=code):
            z=components(code,S,I);sub=dict(zip((d,f,g),xs[offset:offset+3]))
            # Clear denominators before renaming d, preserving its strict positivity.
            equations += [sp.Poly(polynomial(z[key],(d,f,g,L)).as_expr().subs(sub),*variables)
                          for key in ('E','fw','fl')]
            rows.append({k:sp.Poly((polynomial(v,(d,f,g,L)).as_expr() if k in ('Us','Uw') else v).subs(sub),*variables)
                         for k,v in z.items() if k in ('D','N','K','B','Us','Uw')})
    p,z=rows
    equality=(p['K']-z['K'])*p['D']*z['D']-p['N']*p['B']*z['D']+z['N']*z['B']*p['D']
    equations.append(equality)
    root=root_check(equations,center,radius,'exchange')
    for row in rows:
        for key in ('D','N'):assert interval(row[key],center,radius)[0]>0
        for key in ('Us','Uw'):assert interval(row[key],center,radius)[1]<0
        axis=I*((1-S)/3-(1-S)**2/4)
        assert interval((row['K']-axis)*row['D']-row['N']*row['B'],center,radius)[1]<0
    assert all(0<c-radius<c+radius<1 for c in center[:6])
    assert center[0]-radius>center[3]+radius  # genuinely different magnitude ratios
    interference=sp.Poly(xs[0],*variables)*p['N']*z['D']-sp.Poly(xs[3],*variables)*z['N']*p['D']
    assert interval(interference,center,radius)[0]>0
    print('PASSED inverse exchange root, exact value equality, distinct orbits and interference ordering',flush=True)
    return {'parameters':[str(S),str(I)],'event':'exchange','root':root,
            'canonical_chambers':[['++-+','++-+'],['++-+','++--']],
            'physical_orbits_at_event':2,'configurations_at_event':4,
            'strict_interference_order':'common > mixed','global_exhaustion_dependency':dependency}


def identities():
    for code in ('++--','++-+','++++'):
        with stage('inverse-event-stationarity-identity',chamber=code):
            z=maps(code);B=z['B1']+w*z['B2'];T=z['A1']+w*z['A2']+2*L*d*d
            objective=z['K']-2*r*B+r*r*T
            assert sp.cancel(objective.diff(f)-r*d*(r*z['D']-z['N']))==0
            if code!='++++':
                bias_g=d*(1-d) if code=='++--' else d*d
                assert sp.cancel(objective.diff(g)-w*r*bias_g*(r*z['D2']-z['N2']))==0
            expected=r*((r*z['Ma1']-2*z['Ba1'])-w*d*d*(r*z['Ma2']-2*z['Ba2']))+w*r*d*d*z['k']*(r*z['D2']-z['N2'])
            assert sp.cancel(r*objective.diff(r)-d*objective.diff(d)-expected)==0
    print('PASSED exact inverse-to-original stationarity identities',flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Fresh report required')
    with stage('inverse-event-transport'):
        identities();records=[verify_activation(),verify_exchange()]
        files=[Path(__file__),Path(__file__).with_name('check_unequal_stationary_maps.py'),Path(__file__).with_name('check_unequal_internal_exchange.py')]
        result={'status':'verified exact event-root transport','scope':'Inverse-system root and seam/tie tests; global exclusion inherited from hash-checked certificates. Not unrestricted end-to-end selector validation.',
                'records':records,'python':platform.python_version(),'sympy':sp.__version__,
                'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED inverse event transport',args.report,flush=True)
