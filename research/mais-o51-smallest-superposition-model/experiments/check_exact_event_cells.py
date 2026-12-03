"""Adversarial exact quantifier and one-sided event controls."""
from pathlib import Path
import sys
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
from exact_event_cells import atom,both,either,negate,exists,forall,solve
from threshold_cells import rational

def verdict(formula):
    row,=solve(formula)
    return row['truth']

def verify():
    x,y,l,e,z=sp.symbols('x y l e z')
    assert verdict(forall((x,),exists((y,),atom(y-x,'>'))))
    assert not verdict(exists((x,),forall((y,),atom(x-y,'>'))))
    assert not verdict(forall((x,),exists((y,),atom(y*y-x))))
    assert not verdict(exists((x,),atom(x*x+1)))
    assert verdict(negate(exists((x,),atom(x*x+1))))
    rows=list(solve(exists((x,),atom(x*x-l)),(l,)))
    assert all(row['truth']==(rational(0)<=__import__('disappearance_selector').read_value(row['sample'][0])) for row in rows)
    # Same limiting orbit y=lambda at zero: a genuine corner crossing.
    def approach(root,side,positive):
        return forall((e,),either(atom(e,'<='),exists((l,y),both(
            atom(side*l,'>'),atom(e-side*l,'>'),atom(y-l),
            atom(e*e-(y-root)**2,'>'),atom(y,'>=' if positive else '<')))))
    assert verdict(approach(0,-1,False))
    assert verdict(approach(0,1,True))
    assert not verdict(approach(0,-1,True))
    assert not verdict(approach(1,-1,False))
    # Tangency y=lambda^2 touches the interface but does not cross its label.
    touch=forall((e,),either(atom(e,'<='),exists((l,y),both(
        atom(-l,'>'),atom(e+l,'>'),atom(y-l*l),atom(e*e-y*y,'>'),atom(y,'<')))))
    assert not verdict(touch)
    # Reject invalid variable capture rather than silently reinterpreting it.
    try:
        list(solve(either(exists((x,),atom(x)),atom(x-1)),(x,)))
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted captured variable')
    print('Exact quantifiers, false claims, crossing versus touching, and capture controls passed.')

if __name__=='__main__':
    verify()
