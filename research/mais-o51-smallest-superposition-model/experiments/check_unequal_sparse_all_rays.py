"""Global localization and quotient concavity for 0<I<=1-S, S near one."""
import argparse,hashlib,json,platform,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from sparse_threshold_chart import chart,coords,x,y,h,t,z,k,a,sp
from progress_log import stage
Q=sp.Rational
KL=Q(4267,10000);Z=Q(1,2**30);LO=Q(1,5);HI=Q(99,100);TRIAL=Q(9,10)

def verify():
    dependency=ROOT/'certificates/unequal-sparse-complete-region-v1.json'
    old=json.loads(dependency.read_text());assert old['status']=='verified'
    for file,digest in old['source_hashes'].items():assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==digest
    signs={}
    def positive(value,label):
        if value<=0:raise ValueError('Failed margin: '+label)
        signs[label]=str(value)
    target,n,den=chart()
    assert sp.expand(den-24*t*t*a**3)==0
    variables=(x,y,h,t,k,z);radii=(5,3,1,HI,1,Q(1,1024))
    def norm(p):
        return sum(abs(c)*sp.prod(r**e for r,e in zip(radii,mon)) for mon,c in sp.Poly(p,*variables).terms())
    lower=24*LO**2*Q(99,100)**3
    assert 1-HI*5/Q(1024)>Q(99,100)
    # Log derivatives of 24*t^2*(1+t*z*x)^3 on this enlarged box.
    first=11;second=51
    assert 2/LO+3*5/Q(1024)/Q(99,100)<first
    assert 2/LO**2+3*(1/Q(1024)/Q(99,100)+(5/Q(1024)/Q(99,100))**2)<second
    nn=norm(n);value=nn/lower;entry=Q(0)
    for i in coords:
        for j in coords:
            entry=max(entry,(norm(n.diff(i,j))+first*(norm(n.diff(i))+norm(n.diff(j)))+(first**2+second)*nn)/lower)
    positive(KL/3-4*Z*entry,'strict quotient Hessian negativity on enlarged box')
    # Near-threshold localization from the previously proved all-winner
    # scalar bound and the feasible maximizing zero-bias trial.
    positive(Q(1,4)-LO,'threshold maximum lower margin')
    positive(Q(7,10)-Q(1,4)/KL,'threshold maximum upper margin')
    positive(Q(2,5)*Q(1,20)**2/6-(500+37908)*Z,'threshold exclusion gap outside [.2,.7]')
    # g0 is the limiting reconstruction excess/q^2 at a=1, zero biases.
    g0=lambda kk,tt:tt**2/3-tt**3/6+kk*(tt**4-2*tt**2)/3
    # On [.99,1], g0'/t increases in t and is minimized in k at one.
    positive(-Q(1,2)+8*KL*HI/3,'g0 derivative factor increases in t')
    positive((2-4)/Q(3)-HI/2+4*HI**2/3,'g0 increases on [.99,1]')
    positive((TRIAL**4-2*TRIAL**2)-(HI**4-2*HI**2),'trial gap minimized at k=1')
    # On t>=1, g0'=1/(6*t^2)+4*k*t*(t^2-1)/3>0.
    gap=g0(Q(1),HI)-g0(Q(1),TRIAL)
    positive(gap-(3600+2*TRIAL**2*value)*Z,'global exclusion of interference >=.99')
    # Bounds for positive-bias winners throughout [.2,.99].
    amin=1-15*Z;bmax=Z**2/(2*(1-Z**2)**2)
    positive(amin-HI,'strong chamber strict positive corner')
    positive(LO-bmax,'strong chamber negative corner')
    # t-t^2/a is concave in t, so check both interval endpoints.
    for tt in (LO,HI):positive(tt-tt**2/amin-bmax,'weak mixed corner '+str(tt))
    positive(3-1/(2*(1-Z**2)**2*LO),'strong bias normalized y bound')
    positive(1-Z/(2*(1-Z**2)**2*LO),'weak bias normalized h bound')
    # The sign acceptance path must reject fabricated opposite bounds.
    for false,label in ((-gap,'false reversed trial gap'),(4*Z*entry-KL/3,'false positive quotient curvature')):
        try:positive(false,label)
        except ValueError:pass
        else:raise AssertionError('False claim accepted')
    return {'status':'verified','scope':'all positive-penalty rays for 0<q<=2^-60 and 0<I<=q',
            'participation_dependency_sha256':hashlib.sha256(dependency.read_bytes()).hexdigest(),
            'q_upper':str(Z**2),'participating_k_window':[str(KL),'1'],
            'all_winner_interference_window':[str(LO),str(HI)],
            'quotient_shape_order':['x','y','h','t'],
            'quotient_shape_box':[['-5','5'],['-3','3'],['-1','1'],[str(LO),str(HI)]],
            'quotient_value_error_per_unit_z':str(value),'quotient_Hessian_entry_error_per_unit_z':str(entry),
            'margins':signs,'false_gap_rejected':True,'false_curvature_rejected':True}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report')
    with stage('sparse-all-rays'):
        report=verify()
        files=[Path(__file__),ROOT/'solver/sparse_threshold_chart.py',ROOT/'algebraic/unified_loss.py']
        report['source_hashes']={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        from importlib.metadata import version
        report.update(python=platform.python_version(),versions={p:version(p) for p in ('sympy','numpy')})
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED all sparse rays with I<=q',args.report,flush=True)
