"""Exact algebraic certificate contract for the 72 MAIS stationary systems.

Reconstructs the objective, derivatives, closed chamber conditions and saturation
itself. A certificate supplies proofs, not a replacement system. A successful
check proves a global value and an attaining point, not the full minimizer set.
"""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from pathlib import Path
import re
import sys
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
import algebraic_candidates as model
from exact_certificate_rules import IsolatedRoot,zero_at_root
from algebraic_coverage import check_cover

a,t,b1,b2=model.VARIABLES
u,r=sp.symbols('u r')
VARIABLES=(a,t,b1,b2,u,r)
SECTORS=tuple((sign,c1,c2) for sign,codes in ((-1,model.NEGATIVE_CODES),(1,model.POSITIVE_CODES))
              for c1,c2 in product(codes,repeat=2))


def rational_text(value):
    if not isinstance(value,str) or re.fullmatch(r'-?\d+(?:/[1-9]\d*)?',value) is None:
        raise ValueError('Expected an exact rational string')
    return sp.Rational(Fraction(value))


def univariate(coefficients):
    if not isinstance(coefficients,list) or not coefficients:
        raise ValueError('Missing polynomial coefficients')
    return sp.Poly.from_list([rational_text(c) for c in coefficients],r,domain=sp.QQ)


def root_sign(root,expression):
    P,lo,hi=root.checked()
    N=sp.Poly(expression,r,domain=sp.QQ)
    if zero_at_root(root,N):return 0
    for _ in range(4096):
        if N.degree()==0:return int(sp.sign(N.as_expr()))
        if N.eval(lo)!=0 and N.eval(hi)!=0 and N.count_roots(lo,hi)==0:
            return int(sp.sign(N.eval(lo)))
        mid=(lo+hi)/2
        if P.eval(mid)==0:return int(sp.sign(N.eval(mid)))
        if P.count_roots(lo,mid)==1:hi=mid
        else:lo=mid
    raise ValueError('Exact sign unresolved within the refinement budget')


def parameters(cert):
    data=cert['root']
    if set(data)!={'polynomial','interval'} or len(data['interval'])!=2:
        raise ValueError('Invalid selected parameter root')
    root=IsolatedRoot(univariate(data['polynomial']),*[rational_text(v) for v in data['interval']])
    root.checked()
    if set(cert['parameters'])!={'S','I','lambda'}:raise ValueError('Invalid parameter fields')
    S,I,lam=(univariate(cert['parameters'][name]).as_expr() for name in ('S','I','lambda'))
    if any(root_sign(root,e)<=0 for e in (S,1-S,I,lam)):
        raise ValueError('Inadmissible parameter root')
    bound=univariate(cert['minimum']).as_expr()
    return root,S,I,lam,bound


@lru_cache(maxsize=72)
def symbolic_sector(sign,c1,c2):
    if (sign,c1,c2) not in SECTORS:raise ValueError('Unknown activation sector')
    return model.numerator(sign,c1,c2)


def reconstruct(root,S,I,lam,bound,sector):
    sign,c1,c2=sector
    N,D=symbolic_sector(*sector)
    N=sp.expand(N.subs({model.S:S,model.I:I,model.lam:lam},simultaneous=True))
    def poly(e):return sp.Poly(e,*VARIABLES,domain=sp.QQ)
    equations=[poly(a*sp.diff(N,a)-3*N),poly(t*sp.diff(N,t)-5*N),
               poly(sp.diff(N,b1)),poly(sp.diff(N,b2)),poly(u*a*t-1),poly(root.polynomial.as_expr())]
    # a,t>=0 plus u*a*t=1 implies a,t>0, so D=12*a^3*t^5>0.
    inequalities=[poly(a),poly(t),poly(r-root.lo),poly(root.hi-r)]
    for alpha,bias,code in ((a,b1,c1),(t*t/a,b2,c2)):
        for corner,ch in zip(model.corner_values(alpha,sign*t,bias),code):
            inequalities.append(poly(sp.cancel(a*corner)*(1 if ch=='+' else -1)))
    return equations,inequalities,poly(N-bound*D)


def multivariate(data):
    """Sparse rational coefficient/exponent JSON; never evaluate input strings."""
    if not isinstance(data,list):raise ValueError('Expected polynomial term list')
    out=sp.S.Zero
    for term in data:
        if not isinstance(term,dict) or set(term)!={'coefficient','powers'}:
            raise ValueError('Invalid polynomial term')
        powers=term['powers']
        if len(powers)!=len(VARIABLES) or any(type(e) is not int or not 0<=e<=64 for e in powers):
            raise ValueError('Invalid polynomial exponents')
        out+=rational_text(term['coefficient'])*sp.prod(v**e for v,e in zip(VARIABLES,powers))
    return sp.Poly(out,*VARIABLES,domain=sp.QQ)


def decode_tree(node,depth=0):
    if depth>64 or not isinstance(node,dict):raise ValueError('Invalid proof tree')
    out=dict(node)
    if node.get('rule') in ('bound','empty'):
        out['terms']=[]
        for term in node['terms']:
            if set(term)!={'coefficient','square','constraints'}:raise ValueError('Invalid bound term')
            out['terms'].append(dict(coefficient=rational_text(term['coefficient']),
                                     square=multivariate(term['square']),constraints=term['constraints']))
    elif node.get('rule')=='sign':
        out['polynomial']=multivariate(node['polynomial'])
        out['positive']=decode_tree(node['positive'],depth+1)
        out['negative']=decode_tree(node['negative'],depth+1)
    elif node.get('rule')=='factor':
        out['left_factor']=multivariate(node['left_factor']);out['right_factor']=multivariate(node['right_factor'])
        out['left']=decode_tree(node['left'],depth+1);out['right']=decode_tree(node['right'],depth+1)
    else:raise ValueError('Unknown or unresolved proof rule')
    if 'multipliers' in node:out['multipliers']=[multivariate(p) for p in node['multipliers']]
    return out


def check_witness(root,S,I,lam,bound,witness):
    variance=(1-S)/3-(1-S)**2/4
    axis=variance*(I if root_sign(root,I-1)<=0 else 1)
    if root_sign(root,axis-bound)<0:raise ValueError('Proposed minimum exceeds the axis competitor')
    if witness.get('type')=='axis':
        if root_sign(root,axis-bound)!=0:raise ValueError('Axis does not attain proposed value')
        return 'axis'
    if witness.get('type')!='non_axis' or witness.get('sign') not in (-1,1):
        raise ValueError('Missing attaining witness')
    sign=witness['sign']
    coordinates=[univariate(witness[k]).as_expr() for k in ('a','t','b1','b2')]
    A,T,B1,B2=coordinates
    if root_sign(root,A)<=0 or root_sign(root,T)<=0:raise ValueError('Nonpositive witness weights')
    codes=[]
    for alpha,bias in ((A,B1),(T*T/A,B2)):
        # Multiply corners by A>0 to retain polynomial exact-sign queries.
        codes.append(''.join('+' if root_sign(root,sp.cancel(A*c))>=0 else '-'
                             for c in model.corner_values(alpha,sign*T,bias)))
    N,D=symbolic_sector(sign,*codes)
    subs={model.S:S,model.I:I,model.lam:lam,a:A,t:T,b1:B1,b2:B2}
    gap=sp.cancel((N-bound*D).subs(subs,simultaneous=True))
    n,d=sp.fraction(gap)
    if root_sign(root,d)==0 or root_sign(root,n)!=0:raise ValueError('Witness does not attain claimed loss')
    return 'non_axis'


def verify(cert):
    if cert.get('schema')=='mais-algebraic-axis-v1':
        root,S,I,lam,bound=parameters(cert)
        check_witness(root,S,I,lam,bound,{'type':'axis'})
        if root_sign(root,lam-bound)<0:
            raise ValueError('Regularization is below the proved global axis bound')
        mu=(1-S)/2
        configurations=[]
        comparison=root_sign(root,I-1)
        if comparison<=0:configurations.extend([(1,0,0,mu),(-1,0,0,mu)])
        if comparison>=0:configurations.extend([(0,1,mu,0),(0,-1,mu,0)])
        return {'global_optimality_verified':True,'attainment_verified':True,
                'minimizer_set_complete':True,'proof':'T11 including equality; exact algebraic parameter signs',
                'root':cert['root'],'minimum_coefficients':cert['minimum'],
                'minimizers':[[[str(c) for c in sp.Poly(v,r).all_coeffs()] for v in row]
                              for row in configurations]}
    if cert.get('schema')!='mais-72-sector-global-v1':raise ValueError('Wrong global certificate schema')
    expected={f'{s}:{c1}:{c2}' for s,c1,c2 in SECTORS}
    if not isinstance(cert.get('sectors'),dict) or set(cert['sectors'])!=expected:
        raise ValueError('All 72 sectors are mandatory; interfaces are included as closed conditions')
    root,S,I,lam,bound=parameters(cert)
    witness=check_witness(root,S,I,lam,bound,cert['witness'])
    leaves=0
    for sector in SECTORS:
        equations,inequalities,target=reconstruct(root,S,I,lam,bound,sector)
        key=':'.join(map(str,sector))
        leaves+=check_cover(equations,VARIABLES,inequalities,target,decode_tree(cert['sectors'][key]))
    return {'global_optimality_verified':True,'attainment_verified':True,
            'all_stationary_sectors_covered':72,'cover_leaves':leaves,
            'witness_type':witness,'minimizer_set_complete':False,
            'proof_dependencies':['global minimizer existence','C1 loss across interfaces',
                                  'axis classification','exact chamber formula','polynomial cover identities']}
