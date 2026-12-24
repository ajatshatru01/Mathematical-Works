"""Exact affine predictor substitution using Taylor shifts and binomial shears."""
import sympy as sp
from math import comb
from check_unequal_transition_bands import uniform_root
Q=sp.Rational

def predictor_polynomial(p,variables,parameter,center,mid,slopes):
    """p(c+delta+v*eta,mid+eta), retaining parameter's name for eta."""
    gens=(*variables,parameter)
    shifted=sp.Poly(p.as_expr(),*gens).to_field().shift_list([*center,mid])
    terms=shifted.as_dict()
    for axis,slope in enumerate(slopes):
        if slope==0:continue
        result={};weights={}
        for powers,value in terms.items():
            degree=powers[axis]
            if degree not in weights:weights[degree]=[comb(degree,j)*slope**(degree-j) for j in range(degree+1)]
            for j,weight in enumerate(weights[degree]):
                key=list(powers);key[axis]=j;key[-1]+=degree-j;key=tuple(key)
                result[key]=result.get(key,Q(0))+value*weight
        terms={key:value for key,value in result.items() if value}
    return sp.Poly.from_dict(terms,gens,domain=sp.QQ)

def moving_root(equations,variables,parameter,center,box,band,endpoints):
    mid=sum(band)/2;half=(band[1]-band[0])/2
    slopes=[(hi-lo)/(2*half) for lo,hi in zip(*endpoints)]
    ranges=[(c-abs(v)*half,c+abs(v)*half) for c,v in zip(center,slopes)]
    radii=[min(lo-a,b-hi) for (lo,hi),(a,b) in zip(ranges,box)]
    if not all(r>0 for r in radii):raise ValueError('Predictor is outside its enclosing box')
    transformed=[predictor_polynomial(p,variables,parameter,center,mid,slopes) for p in equations]
    ratio,derivative,correction=uniform_root(transformed,variables,parameter,[Q(0)]*len(variables),
                                            [(-r,r) for r in radii],(-half,half))
    inner=[(lo+da,hi+db) for (lo,hi),(da,db) in zip(ranges,correction)]
    assert all(a<=lo<hi<=b for (a,b),(lo,hi) in zip(box,inner))
    actual=None if derivative is None else [(a+v,b+v) for (a,b),v in zip(derivative,slopes)]
    return ratio,actual,inner

def controls():
    x,y,l=sp.symbols('x y l');p=sp.Poly((x*y+l)**3+2*x*l*l+1,x,y,l)
    center=[Q(2,3),-Q(3,7)];mid=Q(1,5);slopes=[Q(7,11),-Q(2,5)]
    expected=sp.Poly(p.as_expr().subs({x:center[0]+x+slopes[0]*l,y:center[1]+y+slopes[1]*l,l:mid+l},simultaneous=True),x,y,l)
    assert predictor_polynomial(p,(x,y),l,center,mid,slopes)==expected
    equations=[sp.Poly(x-l,x,y,l),sp.Poly(y-2*l,x,y,l)]
    box=[(-Q(11,10),Q(11,10)),(-Q(21,10),Q(21,10))]
    args=((x,y),l,[Q(0),Q(0)],box,(-Q(1),Q(1)),[[-Q(1),-Q(2)],[Q(1),Q(2)]])
    result=moving_root(equations,*args)
    assert result[0]==0 and result[1]==[(Q(1),Q(1)),(Q(2),Q(2))]
    try:moving_root([equations[0]-1,equations[1]],*args)
    except ValueError:pass
    else:raise AssertionError('Accepted false affine-predictor root')
    print('Exact affine substitution identity and false-root controls passed',flush=True)
