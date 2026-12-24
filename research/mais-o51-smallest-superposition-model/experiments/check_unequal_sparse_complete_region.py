"""Exact bounds for whole-ray uniqueness near sparse participation.

Uniform localization is inherited from the proved sparse scalar estimates.
This checker verifies the new localization margins and convexity after
changing nuisance coordinates. It does not sample a parameter grid.
"""
import argparse,hashlib,json,platform,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from sparse_threshold_chart import chart,x,y,h,t,k,z,sp
from progress_log import stage
Q=sp.Rational
X,Y,H=sp.symbols('X Y H')
KL=Q(4267,10000);KU=Q(427,1000)
TL=Q(55,100);TU=Q(65,100);ZMAX=Q(1,2**30)

def require_positive(value,label):
    if value<=0:raise ValueError('Unproved positive margin: '+label)
    return str(value)

def verify():
    signs={}
    def positive(value,label):signs[label]=require_positive(value,label)
    alpha=lambda kk:(2*kk-1)/6
    fk=lambda kk,tt:alpha(kk)+tt/12-kk*tt**2/6
    maximum=lambda kk:alpha(kk)+1/(96*kk)
    positive(Q(1,4)/KU-TL,'limiting maximum above lower ratio')
    positive(TU-Q(1,4)/KL,'limiting maximum below upper ratio')
    for endpoint in (TL,TU):
        positive(-fk(KU,endpoint)-500*ZMAX,'exclude ratio endpoint '+str(endpoint))
    positive(-maximum(KL)-500*ZMAX,'no participation at lower importance')
    positive(maximum(KU)-37908*ZMAX,'participation at upper importance')
    positive(KL-Q(1,4),'limiting quotient decreases above interference one')
    # Existing sparse estimates apply on k in [2/5,1], z<=2^-30.
    assert Q(2,5)<KL<KU<1 and ZMAX<=Q(1,2**30)
    # Bounds place every localized physical winner strictly in the new box.
    positive(4-5*TU,'X margin');positive(2-3*TU,'Y margin');positive(1-TU,'H margin')
    positive(1-15*ZMAX-TU,'first feature stronger')
    # Positive biases obey b_i <= q/(2 S^2). These strict corner margins
    # force (++-+,++--) in original feature order, throughout localization.
    ALOW=1-15*ZMAX;AHIGH=1+15*ZMAX
    bmax=ZMAX**2/(2*(1-ZMAX**2)**2)
    positive(ALOW-TU,'strong positive corner')
    positive(TL-bmax,'strong negative interfering corner')
    positive(TL-TU**2/ALOW-bmax,'weak negative double corner')
    positive(TL**2/AHIGH,'weak positive signal corner')
    with stage('sparse-strip-symbolic-coordinate-change'):
        target,n,d=chart()
        remainder=sp.cancel((-2*t*t*n/d).subs({x:X/t,y:Y/t,h:H/t},simultaneous=True))
        num,den=sp.fraction(remainder)
        assert sp.expand(den-12*t*(1+z*X)**3)==0
        # G=(J-Iv)/q^2. Its limiting expression, at Lambda=0, is
        # -2*t^2*f_k(t)+X^2/3+Y^2+k*H^2. The remainder is z*num/den.
        limit=-2*t*t*fk(k,t)+X*X/3+Y*Y+k*H*H
        assert sp.cancel(-2*t*t*target.subs({x:X/t,y:Y/t,h:H/t},simultaneous=True)-limit)==0
    with stage('sparse-strip-uniform-Hessian-bound'):
        variables=(X,Y,H,t,k,z);coords=(X,Y,H,t)
        radii=(Q(4),Q(2),Q(1),TU,KU,Q(1,1024))
        def norm(p):
            return sum(abs(c)*sp.prod(r**e for r,e in zip(radii,mon))
                       for mon,c in sp.Poly(p,*variables).terms())
        # Bound log derivatives of den=12*t*(1+zX)^3. Shape
        # derivatives do not differentiate z or k.
        amin=Q(99,100)
        assert 1-Q(4,1024)>amin
        lower=12*TL*amin**3
        first=1/TL+3*Q(1,1024)/amin
        second=1/TL**2+3*Q(1,1024)**2/amin**2
        nn=norm(num);entries=[]
        for i in coords:
            for j in coords:
                entries.append((norm(sp.diff(num,i,j))+first*(norm(sp.diff(num,i))+norm(sp.diff(num,j)))
                               /lower+(first**2+second)*nn/lower))
        bound=max(entries)
        # All mixed limiting Hessian entries vanish. The t entry at
        # Lambda=0 is 4*k*t^2-t-4*alpha(k); Lambda>=0 only adds 4*Lambda.
        positive(8*KL*TL-1,'limiting t curvature increases with t')
        tcurvature=4*KL*TL**2-TL-4*alpha(KU)
        minimum=min(Q(2,3),Q(2),2*KL,tcurvature)
        positive(minimum-Q(1,20),'limiting curvature exceeds one twentieth')
        positive(minimum-4*ZMAX*bound,'strict full Hessian diagonal dominance')
        positive(KL/3-4*37908*ZMAX,'strict quotient concavity in old chart')
    # Adversarial controls use the same acceptance predicate.
    for false,label in ((fk(KU,TL)+500*ZMAX,'reversed localization'),
                        (-minimum,'negative purported curvature')):
        try:require_positive(false,label)
        except ValueError:pass
        else:raise AssertionError('Accepted a false certificate margin')
    return {'status':'verified','scope':'uniform full-ray localization and strict convexity near sparse participation',
            'parameter_strip':{'q':['0',str(ZMAX**2)],'q_lower_open':True,'k':[str(KL),str(KU)],'I':'k*q'},
            'interference_interval':[str(TL),str(TU)],
            'shape_order':['X','Y','H','t'],'shape_box':[['-4','4'],['-2','2'],['-1','1'],[str(TL),str(TU)]],
            'coordinates':{'a':'1+z*X','c':'t^2/a','b1':'z^2*Y','b2':'z*H','q':'z^2'},
            'limiting_objective':str(limit),'remainder_numerator':str(num),'remainder_denominator':str(den),
            'hessian_error_per_unit_z':str(bound),'limiting_curvature_lower_bound':str(minimum),
            'margins':signs,'false_localization_rejected':True,'false_curvature_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('sparse-complete-participation-strip'):
        report=verify()
        files=[Path(__file__),ROOT/'solver/sparse_threshold_chart.py',ROOT/'algebraic/unified_loss.py',
               ROOT/'experiments/check_unequal_sparse_window.py']
        report['source_hashes']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        from importlib.metadata import version
        report.update(python=platform.python_version(),versions={p:version(p) for p in ('sympy','numpy')})
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED sparse whole-ray participation strip',args.report,flush=True)
