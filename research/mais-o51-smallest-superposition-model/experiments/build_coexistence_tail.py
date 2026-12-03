"""Bounded discovery of exact positivity trees for the three-fifths tail.

This polynomial check alone does not prove global coexistence.
"""
from pathlib import Path
import json,sys,time
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'algebraic'))
sys.path.insert(0,str(ROOT/'solver'))
from unified_loss import chamber_loss
from rational_bernstein import coefficients,bisect,replay


def polynomials():
    k,h,t=sp.symbols('k h t')
    a=1+k*t;c=t*t/a;v=sp.Rational(7,75)
    for sign,code,lo,hi in [(-1,'-+-+',-5,0),(-1,'++-+',0,1),
                             (1,'-+-+',-5,-1),(1,'-+++',-1,0),(1,'++++',0,1)]:
        loss=chamber_loss(sp.Rational(3,5),a,sign*t,h*t,code)
        expr=sp.cancel((loss+v*((1-c)**2+t*t)+2*sp.Rational(333,10000)*t*t-v)/t**2)
        numerator=sp.cancel(expr*a**3)
        poly=sp.Poly(numerator,k,h,t,domain=sp.QQ)
        yield sign,code,poly,[(-4,4),(lo,hi),(0,sp.Rational(1,1024))]


def main():
    started=time.monotonic();nodes=0
    def build(degrees,values,depth=0):
        nonlocal nodes
        nodes+=1
        if min(values.values())>0:return {'positive':True}
        if depth>=36 or nodes>100000 or time.monotonic()-started>180:
            raise RuntimeError('Bound reached; no positivity claim')
        # Tiny t width is already incorporated; focus on the two slope axes.
        axis=depth%2
        left,right=bisect(degrees,values,axis)
        return {'axis':axis,'left':build(degrees,left,depth+1),'right':build(degrees,right,depth+1)}
    trees=[]
    for sign,code,poly,box in polynomials():
        degrees,values=coefficients(poly,box)
        tree=build(degrees,values)
        leaves=replay(degrees,values,tree)
        print(sign,code,'degrees',degrees,'leaves',leaves,flush=True)
        trees.append({'sign':sign,'chamber':code,'tree':tree})
    out={'schema':'mais-three-fifths-tail-positivity-v1','tau':'1/1024',
         'lambda_lower':'333/10000','trees':trees,'scope':'Rescaled polynomial positivity only'}
    (ROOT/'certificates/coexistence-tail-positivity.json').write_text(json.dumps(out)+'\n')
    print('PASS',nodes,'nodes',time.monotonic()-started,flush=True)


if __name__=='__main__':main()
