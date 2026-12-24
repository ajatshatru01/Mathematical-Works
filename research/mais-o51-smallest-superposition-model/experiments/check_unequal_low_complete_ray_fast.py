"""Adaptive exact whole-ray completion for S=.3, I=.99999.

Numerical stationary roots propose boxes only. Every accepted panel has
uniform root existence, curvature, feasibility, interference separation,
and exhaustive global exclusions. Checkpoints retain completed panels.
"""
import argparse,json,hashlib,platform,sys
from pathlib import Path
import check_unequal_low_exchange_preconditioned as base
from check_unequal_internal_exchange import contraction
from check_unequal_transition_bands import uniform_root
from moving_stationary_root_fast import moving_root,controls as moving_controls
from check_symmetric_threshold_band import cover
sp,Q,d,f,g,ell=base.sp,base.Q,base.d,base.f,base.g,base.ell
VARS=base.VARS;ROOT=base.ROOT
from progress_log import stage,emit

def digest(value):return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def checked(name):
    p=ROOT/'certificates'/name;r=json.loads(p.read_text());assert r['status']=='verified'
    for file,h in r.get('source_hashes',{}).items():assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==h
    return r,hashlib.sha256(p.read_bytes()).hexdigest()

class Checker:
    def __init__(self,tie):
        self.K,self.T,self.B=base.systems()[0,'++-+']
        self.eq=[2*self.B.diff(x)*self.T-self.B*self.T.diff(x) for x in VARS]
        c=list(map(Q,tie['proof_inputs']['center']))
        self.seeds=[c[:3],c[3:6]];self.hints={}

    def hint(self,branch,penalty):
        key=(branch,penalty)
        if key not in self.hints:
            previous=[(abs(penalty-p),value) for (b,p),value in self.hints.items() if b==branch]
            seed=min(previous,key=lambda row:row[0])[1] if previous else self.seeds[branch]
            root=sp.nsolve([p.as_expr().subs(ell,penalty) for p in self.eq],VARS,seed,prec=65,tol=sp.Float('1e-55'),maxsteps=100)
            point=[sp.floor(x*10**30)/10**30 for x in root]
            assert (Q(9,10)<point[0]<1) if branch==0 else (Q(4,10)<point[0]<Q(7,10))
            self.hints[key]=point
        return self.hints[key]

    def panel(self,band,previous=None,stored=None):
        base.activation_preconditions(band)
        records=[];outer=[];trials=[]
        # Continue only potentially winning branches: a losing stationary
        # branch need not persist to zero or to the activation interface.
        branch_ids=[0] if band[1]<=Q(6,10000) else [1] if band[0]>=Q(61,100000) else [0,1]
        for position,branch in enumerate(branch_ids):
            if stored:
                assert stored['branches'][position]['branch']==branch
                box=[tuple(map(Q,row)) for row in stored['branches'][position]['outer_box']]
                trial=list(map(Q,stored['branches'][position]['trial']))
                endpoints=[list(map(Q,p)) for p in stored['branches'][position]['endpoint_centers']]
            else:
                hints=[self.hint(branch,lv) for lv in (band[0],sum(band)/2,band[1])]
                padding=[Q(1,10**5)]*3 if branch==0 else [Q(1,10**5),Q(1,10**6),Q(1,10**5)]
                # Numerical hints only propose a box. Give the affine
                # predictor room for its observed midpoint curvature;
                # contraction, feasibility and global exclusions still
                # certify every accepted box exactly.
                padding=[max(padding[j],4*abs(hints[1][j]-(hints[0][j]+hints[2][j])/2)) for j in range(3)]
                padding[0]=min(padding[0],(1-max(p[0] for p in hints))/4)
                box=[(min(p[j] for p in hints)-padding[j],max(p[j] for p in hints)+padding[j]) for j in range(3)]
                trial=hints[1];endpoints=[hints[0],hints[2]]
            assert all(0<lo<hi<1 for lo,hi in box[:2]) and box[2][0]>0
            if branch==0:assert box[2][1]<1
            assert all(0<x<1 for x in trial)
            with stage('low-ray-panel-branch',branch=branch,penalty=list(map(str,band))):
                base.curvature(box,band)
                center=[(a+b)/2 for a,b in box]
                ratio,derivatives,inner=moving_root(self.eq,VARS,ell,trial,box,band,endpoints)
                cover([self.T],inner+[band]);cover([self.B],inner+[band])
                cover([self.B*self.B-(self.K-base.I*base.v.subs(base.s,base.S))*self.T],inner+[band])
                sep=base.poly(d)*self.B-Q(55,100)*self.T if branch==0 else self.T/2-base.poly(d)*self.B
                cover([sep],inner+[band])
                # Tiny endpoint contractions provide physical feasibility
                # and identify adjacent uniform branches without relying on
                # proximity of numerical approximations.
                endpoint_radius=Q(1,10**15)
                for lv,point in zip(band,endpoints):
                    polys=[sp.Poly(p.as_expr().subs(ell,lv),*VARS) for p in self.eq]
                    contraction(polys,point,endpoint_radius)
                    assert all(a<z-endpoint_radius<z+endpoint_radius<b for z,(a,b) in zip(point,inner))
                    assert all(0<z-endpoint_radius<z+endpoint_radius<1 for z in point)
                if branch==1 and inner[2][1]>=1:
                    # An increasing g(lambda), with upper endpoint g<1,
                    # keeps the entire continued branch in the chamber.
                    if derivatives is None or derivatives[2][0]<=0:
                        raise ValueError('Weak-corner feasibility needs a smaller penalty panel')
                if previous:
                    shared=[row for row in previous['branches'] if row['branch']==branch]
                    if shared:
                        old=[tuple(map(Q,row)) for row in shared[0]['inner_box']]
                        assert all(a<z-endpoint_radius<z+endpoint_radius<b for z,(a,b) in zip(endpoints[0],old))
                records.append({'branch':branch,'outer_box':[[str(a),str(b)] for a,b in box],
                                'inner_box':[[str(a),str(b)] for a,b in inner],
                                'trial':list(map(str,trial)),'endpoint_centers':[list(map(str,p)) for p in endpoints],
                                'endpoint_radius':str(endpoint_radius),'contraction_ratio':str(ratio),
                                'derivatives':[[str(a),str(b)] for a,b in derivatives] if derivatives else None})
                outer.append(box);trials.append(trial)
        if len(outer)==2:assert outer[1][0][1]<outer[0][0][0]
        leaves=base.exclusions(band,outer,trials)
        return {'penalty_band':list(map(str,band)),'branches':records,'exclusion_leaves':leaves}

def main(args):
    base.controls();moving_controls()
    tie,th=checked('unequal-low-exchange-v1.json')
    activation,ah=checked('unequal-activation-transition-v2.json')
    activation_band,abh=checked('unequal-activation-band-v2.json')
    upper,uh=checked('unequal-activation-upper-ray-v2.json')
    threshold,ch=checked('unequal-activation-ray-threshold-v1.json')
    assert activation_band['transition_sha256']==ah and upper['activation_sha256']==ah and upper['threshold_sha256']==ch
    end=Q(activation_band['penalty_band'][0])
    dependencies={'tie':th,'activation':ah,'activation_band':abh,'upper_ray':uh,'threshold':ch}
    files=[Path(__file__),Path(base.__file__),Path(__file__).with_name('check_unequal_low_exchange.py'),Path(__file__).with_name('check_unequal_internal_exchange.py'),
           Path(__file__).with_name('moving_stationary_root_fast.py'),
           Path(__file__).with_name('check_unequal_transition_bands.py'),Path(__file__).with_name('check_unequal_parameter_rectangle.py'),
           Path(__file__).with_name('check_intermediate_disappearance.py'),Path(__file__).with_name('check_symmetric_threshold_band.py'),
           Path(__file__).with_name('integer_bernstein_cover.py')]
    hashes={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    checker=Checker(tie);panels=[];prefix_evidence=None
    if args.input:
        source=json.loads(args.input.read_text());assert source['status']=='verified'
        prefix_evidence=source.get('prefix_evidence')
        assert source['dependencies']==dependencies
        for old in source['panels']:
            band=tuple(map(Q,old['penalty_band']))
            panels.append(checker.panel(band,panels[-1] if panels else None,old))
    else:
        if args.checkpoint.exists():
            checkpoint=json.loads(args.checkpoint.read_text())
            assert checkpoint['source_hashes']==hashes and checkpoint['dependencies']==dependencies
            assert checkpoint['panels_sha256']==digest(checkpoint['panels'])
            panels=checkpoint['panels']
            prefix_evidence=checkpoint.get('prefix_evidence')
            print('Resuming',len(panels),'passed panels',flush=True)
        elif args.resume_from:
            # Trusted run checkpoint: retain the original proof provenance.
            # --input on the final report independently replays every panel,
            # including this prefix, with no checkpoint shortcut.
            checkpoint=json.loads(args.resume_from.read_text())
            assert checkpoint['status']=='partial' and checkpoint['dependencies']==dependencies
            assert checkpoint['panels_sha256']==digest(checkpoint['panels'])
            for name,sha in checkpoint['source_hashes'].items():assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==sha
            panels=checkpoint['panels']
            prefix_evidence={'checkpoint_sha256':hashlib.sha256(args.resume_from.read_bytes()).hexdigest(),
                             'source_hashes':checkpoint['source_hashes'],'panels_sha256':checkpoint['panels_sha256'],
                             'completed_panels':len(panels),'prior_prefix_evidence':checkpoint.get('prefix_evidence')}
            print('Retaining',len(panels),'already certified panels with original source provenance',flush=True)
        start=Q(panels[-1]['penalty_band'][1]) if panels else Q(0)
        def save():
            args.checkpoint.write_text(json.dumps({'status':'partial','dependencies':dependencies,'source_hashes':hashes,
                                                  'panels':panels,'panels_sha256':digest(panels),'prefix_evidence':prefix_evidence},indent=2)+'\n',encoding='utf-8')
        def check_part(lo,hi,depth):
            with stage('low-ray-penalty-panel',left=str(lo),right=str(hi),depth=depth,completed=len(panels)):
                try:
                    result=checker.panel((lo,hi),panels[-1] if panels else None)
                except (ValueError,AssertionError) as error:
                    print('Refining penalty panel',str(lo),str(hi),'reason',str(error),flush=True)
                    emit('refine_penalty_panel',left=str(lo),right=str(hi),reason=str(error),depth=depth)
                    if depth>=args.max_depth:raise
                    mid=(lo+hi)/2;check_part(lo,mid,depth+1);check_part(mid,hi,depth+1)
                    return
                panels.append(result);save()
                print('PASSED panel',len(panels),'through',str(hi),'leaves',result['exclusion_leaves'],flush=True)
        while start<end:
            finish=min(start+Q(args.panel_width),end,*[x for x in (Q(6,10000),Q(61,100000)) if x>start])
            check_part(start,finish,0);start=finish
    assert panels and Q(panels[0]['penalty_band'][0])==0 and Q(panels[-1]['penalty_band'][1])==end
    assert all(Q(a['penalty_band'][1])==Q(b['penalty_band'][0]) for a,b in zip(panels,panels[1:]))
    tie_center=list(map(Q,tie['proof_inputs']['center']));tie_radius=Q(tie['proof_inputs']['radius'])
    matching=[p for p in panels if Q(p['penalty_band'][0])<tie_center[6]-tie_radius and tie_center[6]+tie_radius<Q(p['penalty_band'][1])]
    assert matching
    p=matching[0]
    assert [row['branch'] for row in p['branches']]==[0,1]
    for off,branch in zip((0,3),p['branches']):
        assert all(Q(a)<tie_center[off+j]-tie_radius<tie_center[off+j]+tie_radius<Q(b) for j,(a,b) in enumerate(branch['inner_box']))
    assert tie_center[6]+tie_radius<end
    result={'status':'verified','scope':'complete unequal ray for all positive penalties','S':str(base.S),'I':str(base.I),
            'dependencies':dependencies,'source_hashes':hashes,'panels':panels,'prefix_evidence':prefix_evidence,
            'exclusion_leaves':sum(p['exclusion_leaves'] for p in panels),
            'sequence':'high-ratio common; two common orbits at exchange; low-ratio common; affine-weak after activation; axes at and above continuous disappearance',
            'counts':[2,4,2,2,2],'strong_feature':1,'python':platform.python_version()}
    from importlib.metadata import version
    result['versions']={x:version(x) for x in ('sympy','numpy')}
    args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('VERIFIED COMPLETE LOW UNEQUAL RAY',args.report,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path);p.add_argument('--checkpoint',type=Path,required=True)
    p.add_argument('--resume-from',type=Path,help='Trusted previous run checkpoint; provenance is retained and full --input replay checks every panel')
    p.add_argument('--report',type=Path,required=True);p.add_argument('--panel-width',default='1/10000');p.add_argument('--max-depth',type=int,default=8)
    args=p.parse_args()
    if args.report.exists() or Q(args.panel_width)<=0:p.error('Use a fresh report and positive panel width')
    with stage('complete-low-unequal-ray'):main(args)
