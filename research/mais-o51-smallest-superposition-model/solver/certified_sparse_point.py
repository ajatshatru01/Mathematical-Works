"""Exact participating sparse point, using the proved full-ray localization.

Numerical work proposes a root only. Exact contraction, strict feasibility,
subaxis value and the hash-checked concave-quotient theorem certify it.
This frontend may decline a valid input; it never reports an exclusion then.
"""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from sparse_threshold_chart import chart,coords,z,k,a,t,x,y,h
from check_unequal_internal_exchange import contraction,interval
from exact_root_input import encode
from progress_log import stage

def certify(S,I,penalty):
    S,I,penalty=map(sp.Rational,(S,I,penalty))
    if not (0<S<1 and I>0 and penalty>0):raise ValueError('Invalid domain')
    swapped=I>1; normalized=1/I if swapped else I
    multiplier=I if swapped else sp.Integer(1)
    q=1-S;zz=sp.sqrt(q);kk=normalized/q;ll=penalty/(multiplier*q*q)
    if not (q<=sp.Rational(1,2**60) and sp.Rational(4267,10000)<=kk<=1 and zz.is_Rational):
        raise ValueError('Outside this rational square-root sparse frontend')
    dependency=ROOT/'certificates/unequal-sparse-all-rays-v1.json'
    record=json.loads(dependency.read_text())
    assert record['status']=='verified'
    for file,digest in record['source_hashes'].items():
        assert hashlib.sha256((ROOT/file).read_bytes()).hexdigest()==digest
    prior=ROOT/'certificates/unequal-sparse-complete-region-v1.json'
    assert hashlib.sha256(prior.read_bytes()).hexdigest()==record['participation_dependency_sha256']
    with stage('sparse-point-equations'):
        target,n,den=chart()
        P=sp.cancel((target+z*n/den).subs({z:zz,k:kk}))
        expressions=[P.diff(v) for v in coords[:3]]+[2*(ll-P)-t*P.diff(t)]
        equations=[sp.Poly(sp.fraction(sp.cancel(e))[0],*coords) for e in expressions]
        # Normalization affects conditioning only, never the zero sets.
        equations=[p.monic() for p in equations]
    with stage('sparse-root-proposal'):
        seed=(sp.Rational(1,8)+sp.sqrt(sp.Rational(1,64)+4*kk*((2*kk-1)/6-ll)/3))/(2*kk/3)
        if seed.is_real is not True:raise ValueError('No real proposal in this frontend')
        root=sp.nsolve([p.as_expr() for p in equations],coords,[0,0,0,seed.evalf(90)],prec=90,maxsteps=60,tol=sp.Float('1e-75'))
        center=[sp.floor(v*10**55)/sp.Integer(10**55) for v in root]
    radius=sp.Rational(1,10**40)
    with stage('sparse-exact-root-and-feasibility'):
        ratio=contraction(equations,center,radius)
        box=[(c-radius,c+radius) for c in center]
        assert all(lo<c-radius<c+radius<hi for c,(lo,hi) in zip(center,[(-5,5),(-3,3),(-1,1),(sp.Rational(1,5),sp.Rational(99,100))]))
        def bounds(expr):
            nn,dd=sp.fraction(sp.cancel(expr));pp=sp.Poly(dd,*coords)
            dl,du=interval(pp,center,radius)
            if dl<=0:raise ValueError('Unproved positive denominator')
            nl,nu=interval(sp.Poly(nn,*coords),center,radius)
            values=[nl/dl,nl/du,nu/dl,nu/du]
            return min(values),max(values)
        aa=a.subs(z,zz);cc=t*t/aa;bb=t*q*y;ee=t*zz*h
        for expr in (aa,cc,bb,ee,bb+aa,aa+bb-t,t-bb,ee+cc,t-ee,t-ee-cc,P-ll):
            if bounds(expr)[0]<=0:raise ValueError('Unproved physical or subaxis inequality')
        bad=center.copy();bad[-1]+=sp.Rational(1,10**6)
        try:contraction(equations,bad,radius)
        except ValueError:pass
        else:raise AssertionError('Displaced false root accepted')
    variance=q/3-q*q/4
    loss=multiplier*(normalized*variance+2*t*t*q*q*(ll-P))
    def rf(expr):
        nn,dd=sp.fraction(sp.cancel(expr))
        return {'numerator':encode(sp.Poly(nn,*coords)),'denominator':encode(sp.Poly(dd,*coords))}
    squared=[aa,cc];biases=[bb,ee];codes=['++-+','++--'];signs=[1,-1]
    if swapped:squared.reverse();biases.reverse();codes.reverse();signs.reverse()
    return {'status':'verified exact point classification','backend':'sparse full-ray theorem and exact root contraction',
            'parameters':list(map(str,(S,I,penalty))),'shape_root':{'equations':list(map(encode,equations)),'box':[list(map(str,b)) for b in box],
            'selection':'unique physical competitive root; local existence by exact contraction'},
            'minimum_loss':rf(loss),'axes':[],'nonaxis_orbits':1,'configurations':2,
            'winning_orbits':[{'squared_weights':list(map(rf,squared)),'biases':list(map(rf,biases)),
              'physical_chambers':codes,'strong_feature':2 if swapped else 1,'weight_sign_representative':signs,
              'include_simultaneous_weight_reversal':True}],
            'contraction_ratio':str(ratio),'false_displaced_root_rejected':True,
            'global_dependency':{'path':str(dependency.relative_to(ROOT)).replace('\\','/'),'sha256':hashlib.sha256(dependency.read_bytes()).hexdigest()},
            'proof':'Full-ray theorem localizes every competitive global winner in the concave-quotient box. Its competitive stationary root is unique; the certified physical subaxis root is therefore that global winner.'}
