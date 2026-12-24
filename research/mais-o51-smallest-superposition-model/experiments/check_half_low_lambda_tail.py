"""Two explicit competitors bound the small-interference tail uniformly below 0.023."""
from pathlib import Path
import sys
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algebraic'))
from unified_loss import chamber_loss

def verify():
    q=sp.Rational
    v=q(5,48); tau=q(0.025); lam=q(23,1000)
    r=q(16,25); b=q(37,200)
    upper=2*chamber_loss(q(1,2),r,-r,b,'++-+')+2*lam*r*r
    if not 0<b<r:raise ValueError('Wrong witness chamber')
    bounds=[v/16+v*(1-tau)**2,v*(1-4*tau**2/3)**2]
    if not upper<min(bounds) or not upper<v:raise ValueError('No strict comparison')
    print('Verified witness loss',upper,'and competing lower bounds',bounds)

if __name__=='__main__':verify()
