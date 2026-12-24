"""Exact shape-to-importance and shape-to-penalty stationary maps.

Checks polynomial identities; global exhaustiveness uses the cited sign,
bias, chamber and signal-derivative theorems, not numerical samples.
"""
import argparse,hashlib,json,platform
from pathlib import Path
from functools import lru_cache
from check_intermediate_disappearance import sp,Q,s,a,b,d,f,g,q,v,chamber_moment
from check_unequal_parameter_rectangle import ROOT
from progress_log import stage
r,w,L=sp.symbols('scale relative_importance normalized_penalty')

@lru_cache(None)
def maps(code):
    strong=chamber_moment(s,a,-d,b,'++-+')
    strongB=strong.diff(a)/2
    sub={a:1,b:d*f}
    A1,B1,D,N,Ma1,Ba1=[sp.cancel(z.subs(sub)) for z in
        (strong,strongB,strong.diff(b),2*strongB.diff(b),strong.diff(a),strongB.diff(a))]
    if code=='++++':
        A2=v*(d**4+d**2);B2=v*d**2;K=q/3+w*v
        D2=N2=sp.Integer(0);Ma2=2*v*d**2;Ba2=v;k=sp.Integer(0)
    else:
        weak=chamber_moment(s,a,-d,b,code);weakB=weak.diff(a)/2
        bias=d*(1-d)*g if code=='++--' else d*(1-d+d*g)
        at={a:d*d,b:bias}
        A2,B2,D2,N2,Ma2,Ba2=[sp.cancel(z.subs(at)) for z in
            (weak,weakB,weak.diff(b),2*weakB.diff(b),weak.diff(a),weakB.diff(a))]
        K=(1+w)*q/3;k=g if code=='++--' else 1-g
    Us=sp.cancel(N*Ma1-2*D*Ba1);Uw=sp.cancel(N*Ma2-2*D*Ba2)
    E=sp.cancel(N*D2-D*N2)
    rho=N/D;importance=Us/(d*d*Uw)
    penalty=((B1+importance*B2)/rho-A1-importance*A2)/(2*d*d)
    value=K.subs(w,importance)-rho*(B1+importance*B2)
    return locals()

def verify():
    records=[]
    for code in ('++--','++-+','++++'):
        with stage('stationary-map-identities',chamber=code):
            z=maps(code)
            A1,B1,A2,B2,K,D,N,Ma1,Ba1,Ma2,Ba2,D2,N2,k=[z[n] for n in
                ('A1','B1','A2','B2','K','D','N','Ma1','Ba1','Ma2','Ba2','D2','N2','k')]
            J=K-2*r*(B1+w*B2)+r*r*(A1+w*A2+2*L*d*d)
            Fa1=r*Ma1-2*Ba1;Fa2=r*Ma2-2*Ba2
            # Fixed-interference weight variation, including the bias residual.
            expected=r*(Fa1-w*d*d*Fa2)+w*r*d*d*k*(r*D2-N2)
            residual=sp.cancel(r*sp.diff(J,r)-d*sp.diff(J,d)-expected)
            assert residual==0
            assert sp.cancel((r*D-N).subs(r,z['rho']))==0
            assert sp.cancel((r*D2-N2).subs(r,z['rho'])-z['E']/D)==0
            assert sp.cancel(z['Us']-z['importance']*d*d*z['Uw'])==0
            wrong=sp.cancel(z['Us']-(z['importance']+1)*d*d*z['Uw'])
            assert wrong!=0  # deliberately incorrect recovered importance
            assert sp.cancel(-2*(B1+w*B2)+2*z['rho']*(A1+w*A2+2*L*d*d)).subs(
                {w:z['importance'],L:z['penalty']}).cancel()==0
            expressions={n:str(sp.cancel(z[n])) for n in ('D','N','Us','Uw','E','importance','penalty','value')}
            records.append({'weak_chamber':code,'expressions':expressions,'bias_residual_factor':str(k)})
            print('PASSED stationary map',code,flush=True)
    files=[Path(__file__),Path(__file__).with_name('check_intermediate_disappearance.py')]
    from importlib.metadata import version
    return {'status':'verified','scope':'exact symbolic stationary-map identities for three ordered chamber types; orientation conversion is in the proof',
            'records':records,'false_importance_identity_rejected':True,'python':platform.python_version(),'versions':{'sympy':version('sympy')},
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('unequal-stationary-maps'):
        result=verify();args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED stationary map identities',args.report,flush=True)
