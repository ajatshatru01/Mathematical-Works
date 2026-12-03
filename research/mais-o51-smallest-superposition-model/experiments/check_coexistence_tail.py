"""Independent small-interference exclusion at S=3/5,I=1,lambda>=333/10000.

Reconstructs all five slope polynomials and verifies complete Bernstein trees.
Analytic reduction and bias-uniqueness dependencies are stated in the proof note.
"""
from pathlib import Path
import json,sys
from fractions import Fraction as Q
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from rational_bernstein import coefficients,replay


def verify(cert):
    if (cert.get('schema'),cert.get('tau'),cert.get('lambda_lower')) != (
            'mais-three-fifths-tail-positivity-v1','1/1024','333/10000'):
        raise ValueError('Wrong theorem parameters')
    S=Q(3,5);q=1-S;v=Q(7,75);tau=Q(1,1024);K=8*v/3
    checks=[v/16+v*(1-tau)**2-v,
            q/243+v*(1-4*tau*tau/5)**2-v,
            S*S-K,S*q/24-K*tau*tau,
            16-K/v,16-K*243/(16*q),4-2*K/(S*q),
            Q(1,5)*(1-4*tau*tau/3)-Q(4,5)*tau,
            Q(3,5)-Q(16,9)*tau*tau,1-10*tau]
    if any(x<=0 for x in checks):raise ValueError('Analytic reduction inequality failed')
    cases=[(-1,'-+-+',-5,0),(-1,'++-+',0,1),
           (1,'-+-+',-5,-1),(1,'-+++',-1,0),(1,'++++',0,1)]
    if [(e['sign'],e['chamber']) for e in cert['trees']] != [(s,c) for s,c,_,_ in cases]:
        raise ValueError('Incomplete or duplicated sign/chamber coverage')
    k,h,t=sp.symbols('k h t');a=1+k*t;c=t*t/a
    leaves=0
    for (sign,code,lo,hi),entry in zip(cases,cert['trees']):
        first=chamber_loss(sp.Rational(S),a,sign*t,h*t,code)
        second=sp.Rational(v)*((1-c)**2+t*t)
        scaled=sp.cancel((first+second+sp.Rational(333,5000)*t*t-sp.Rational(v))*a**3/t**2)
        poly=sp.Poly(scaled,k,h,t,domain=sp.QQ)
        degrees,values=coefficients(poly,[(-4,4),(lo,hi),(0,sp.Rational(tau))])
        leaves+=replay(degrees,values,entry['tree'])
    return {'status':'EXACT_COMPUTATIONAL_CERTIFICATE','small_t_exclusion_verified':True,
            'S':'3/5','I':'1','lambda_lower':'333/10000','tau':'1/1024',
            'both_interference_signs':True,'bernstein_leaves':leaves,
            'global_coexistence_verified':False}


if __name__=='__main__':
    cert=json.loads((ROOT/'certificates/coexistence-tail-positivity.json').read_text())
    print(json.dumps(verify(cert),indent=2))
