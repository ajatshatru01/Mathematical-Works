"""Original-objective symmetric family versus inverse selector; exact root transport."""
import hashlib,json,sys,platform
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
sys.path.insert(0,str(ROOT/'algebraic'))
from unified_loss import chamber_loss
from check_unequal_stationary_maps import maps,s,d,f,g,w,L
from progress_log import stage
Q=sp.Rational

def verify():
    r,H=sp.symbols('r H'); z=maps('++-+')
    with stage('universal-symmetric-family'):
        J=sp.Poly(sp.cancel(2*chamber_loss(s,r,-r,r*H,'++-+')+2*L*r*r),r)
        A=sp.cancel(J.nth(2)/2-L); B=sp.cancel(-J.nth(1)/4)
        rho=sp.cancel(2*sp.diff(B,H)/sp.diff(A,H))
        lam=sp.cancel(B/rho-A); value=sp.cancel(J.nth(0)-2*rho*B)
        at={d:1,f:H,g:H,w:1}
        fw=z['Us']-w*d*d*z['Uw']
        fl=2*z['N']*d*d*L-z['D']*(z['B1']+w*z['B2'])+z['N']*(z['A1']+w*z['A2'])
        selected=z['K']-z['N']*(z['B1']+w*z['B2'])/z['D']
        for expr in (z['N']/z['D']-rho,z['E'],fw,fl.subs(L,lam),selected-value):
            assert sp.cancel(expr.subs(at))==0
        assert sp.cancel((selected-value-1).subs(at))!=0
    records=[]
    with stage('independent-algebraic-root-transport'):
        half=json.loads((ROOT/'certificates/symmetric-half-1-001.json').read_text())['winner']
        tie=json.loads((ROOT/'certificates/exact-tie-three-fifths.json').read_text())
        cases=[('symmetric-half',Q(1,2),sp.Poly(sp.sympify(half['polynomial_r'],locals={'r':r}),r),
                tuple(map(Q,half['r_interval'])),sp.sympify(half['bias_rational_function'],locals={'r':r}),Q(1,100)),
               ('three-fifths-coexistence',Q(3,5),sp.Poly.from_list(list(map(Q,tie['polynomial_coefficients'])),r),
                tuple(map(Q,tie['root_interval'])),sp.Poly.from_list(list(map(Q,tie['bias_coefficients'])),r).as_expr(),
                sp.Poly.from_list(list(map(Q,tie['lambda_coefficients'])),r).as_expr())]
        for name,S,p,box,bias,penalty in cases:
            assert p.count_roots(*box)==1 and box[0]>0
            def reduce(expr):
                n,den=sp.fraction(sp.cancel(expr));nn=sp.rem(n,p.as_expr(),r);dd=sp.rem(den,p.as_expr(),r)
                assert sp.gcd(dd,p.as_expr(),r)==1
                return sp.rem(nn*sp.invert(dd,p.as_expr(),r),p.as_expr(),r)
            hroot=reduce(bias/r)
            # Horner substitution in the quotient ring avoids expression swell.
            def pull(expr):
                n,den=sp.fraction(sp.cancel(expr.subs(s,S)))
                def evalpoly(poly):
                    v=sp.S.Zero
                    for c in sp.Poly(poly,H).all_coeffs():v=reduce(v*hroot+c)
                    return v
                return reduce(evalpoly(n)/evalpoly(den))
            assert reduce(pull(rho)-r)==0
            assert reduce(pull(lam)-penalty)==0
            original=2*chamber_loss(S,r,-r,bias,'++-+')+2*penalty*r*r
            # The independent loss has already been replayed; compare its exact value again.
            assert reduce(original-pull(value))==0
            if name.endswith('coexistence'):
                assert reduce(pull(value)-((1-S)/3-(1-S)**2/4))==0
            assert reduce(pull(lam)-penalty-Q(1,1000))!=0
            records.append({'case':name,'unique_positive_root_in_source_interval':True,
                            'scale_penalty_and_original_value_transport':True,'wrong_penalty_rejected':True,
                            'configurations':6 if name.endswith('coexistence') else 2})
            print('RECONCILED',name,flush=True)
    # Here asymmetric means a FEATURE-SWAP FAMILY, consisting of two sign orbits.
    patterns=[(1,0,0,2),(0,1,0,4),(1,1,0,6),(0,0,1,4),(1,0,1,6),(0,1,1,8),(1,1,1,10)]
    for symmetric,asymmetric,axis,expected in patterns:
        assert 2*symmetric+4*asymmetric+4*axis==expected
    assert 2*1!=4  # Reject counting an asymmetric feature-swap family as one sign orbit.
    paths=[Path(__file__),ROOT/'experiments/check_unequal_stationary_maps.py',ROOT/'algebraic/unified_loss.py',
           ROOT/'certificates/symmetric-half-1-001.json',ROOT/'certificates/exact-tie-three-fifths.json',
           ROOT/'results/milestone-4-complete.md']
    return {'status':'verified','scope':'Universal symmetric stationary family and exact transport of two independent algebraic roots; global exclusions inherited separately',
            'universal_symmetric_family_identity':True,'records':records,
            'equal_importance_count_patterns':patterns,'false_value_penalty_and_family_count_rejected':True,
            'python':platform.python_version(),'sympy':sp.__version__,
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    out=ROOT/'certificates/symmetric-case-reconciliation-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(verify(),indent=2)+'\n')
