"""Exact real-zero-set coverage and common-root lifts over QQ.

The equations and inequalities must be reconstructed by the calling checker.
No search flags, floating-point residuals, or sampled arcs are trusted.
"""
import sympy as sp
from exact_certificate_rules import IsolatedRoot, qqpoly, rational


class Ideal:
    def __init__(self, equations, variables):
        self.variables=tuple(variables)
        if not self.variables or len(set(self.variables))!=len(self.variables):
            raise ValueError('Expected distinct variables')
        self.equations=[qqpoly(p,self.variables) for p in equations]
        self.basis=None

    def zero(self, expression):
        if self.basis is None:
            self.basis=sp.groebner([p.as_expr() for p in self.equations],*self.variables,domain=sp.QQ)
        p=sp.Poly(expression,*self.variables,domain=sp.QQ)
        return self.basis.reduce(p.as_expr())[1]==0

    def identity(self, expression, multipliers):
        if len(multipliers)!=len(self.equations):
            raise ValueError('Missing ideal identity multipliers')
        total=sp.S.Zero
        for coefficient,equation in zip(multipliers,self.equations):
            total+=qqpoly(coefficient,self.variables).as_expr()*equation.as_expr()
        if sp.Poly(expression-total,*self.variables,domain=sp.QQ)!=0:
            raise ValueError('Ideal identity fails')

    def require_radical(self, expression, power=1):
        if not isinstance(power,int) or isinstance(power,bool) or not 1<=power<=32:
            raise ValueError('Invalid radical-membership power')
        if not self.zero(sp.expand(expression**power)):
            raise ValueError('Unproved radical membership')


def check_rur(equations, variables, parameter_index, polynomial, maps,
              relation_powers, intervals):
    """Prove a bijection of ALL real common zeros with ALL real roots of P.

    P is squarefree over QQ; every coordinate is a rational function N_i/D_i
    of one actual coordinate x_j. Membership of P(x_j)^m and
    (D_i(x_j)*x_i-N_i(x_j))^m in the original ideal proves completeness.
    Exact substitution into the ORIGINAL equations proves existence of lifts.
    A new separating linear coordinate can be added as an original equation.
    """
    ideal=Ideal(equations,variables)
    if not isinstance(parameter_index,int) or not 0<=parameter_index<len(variables):
        raise ValueError('Invalid parameter coordinate')
    if not isinstance(polynomial,sp.Poly) or len(polynomial.gens)!=1:
        raise ValueError('Expected a univariate polynomial')
    P=qqpoly(polynomial,polynomial.gens)
    if P.degree()<1 or sp.gcd(P,P.diff()).degree()>0:
        raise ValueError('Parameter polynomial must be nonconstant and squarefree')
    if len(maps)!=len(variables) or len(relation_powers)!=len(variables)+1:
        raise ValueError('Incomplete coordinate relations')
    z=P.gen; parameter=variables[parameter_index]
    substitutions={}
    for variable,pair in zip(variables,maps):
        if len(pair)!=2:raise ValueError('Expected numerator and denominator')
        n,d=(qqpoly(p,P.gens) for p in pair)
        if sp.gcd(P,d).degree()!=0:
            raise ValueError('A coordinate denominator vanishes at a parameter root')
        substitutions[variable]=n.as_expr()/d.as_expr()
    # The chosen coordinate must recover the SAME root, not identify conjugates.
    n,d=maps[parameter_index]
    if (n-sp.Poly(z,z,domain=sp.QQ)*d).rem(P)!=0:
        raise ValueError('Parameter coordinate does not recover its root')
    ideal.require_radical(P.as_expr().subs(z,parameter),relation_powers[0])
    for variable,(n,d),power in zip(variables,maps,relation_powers[1:]):
        ideal.require_radical(d.as_expr().subs(z,parameter)*variable
                               -n.as_expr().subs(z,parameter),power)
    for equation in equations:
        value=sp.cancel(equation.as_expr().subs(substitutions,simultaneous=True))
        n,d=sp.fraction(value)
        if sp.gcd(P,sp.Poly(d,z,domain=sp.QQ)).degree()!=0:
            raise ValueError('Pole in lifted equation')
        if sp.Poly(n,z,domain=sp.QQ).rem(P)!=0:
            raise ValueError('Lift is not a common root of the original equations')
    previous=None
    for interval in intervals:
        if len(interval)!=2:raise ValueError('Invalid root interval')
        _,lo,hi=IsolatedRoot(P,*interval).checked()
        if previous is not None and lo<previous:
            raise ValueError('Overlapping or unsorted root intervals')
        previous=hi
    if len(intervals)!=P.count_roots(-sp.oo,sp.oo):
        raise ValueError('Root enumeration is incomplete')
    return {'common_root_existence_verified':True,'all_real_roots_covered':True,
            'unique_lifts_verified':True,'real_root_count':len(intervals),
            'global_optimality_verified':False}


def check_nonnegative(ideal, inequalities, expression, terms, multipliers=None):
    """Verify expression=sum c*q^2*product(h_j) modulo the original ideal.

    Each h_j is a reconstructed nonnegative constraint. Coefficients c>=0
    are exact rationals. This includes interfaces, repeated roots and singular
    sets, with no smoothness assumption and no division by a variable.
    """
    for h in inequalities:qqpoly(h,ideal.variables)
    total=sp.S.Zero
    for term in terms:
        if set(term)!={'coefficient','square','constraints'}:
            raise ValueError('Invalid nonnegative term')
        coefficient=rational(term['coefficient'])
        if coefficient<0:raise ValueError('Negative square coefficient')
        square=qqpoly(term['square'],ideal.variables)
        product=sp.S.One
        for index in term['constraints']:
            if not isinstance(index,int) or isinstance(index,bool) or not 0<=index<len(inequalities):
                raise ValueError('Invalid constraint index')
            product*=inequalities[index].as_expr()
        total+=coefficient*square.as_expr()**2*product
    if multipliers is not None:
        ideal.identity(expression-total,multipliers)
    elif not ideal.zero(expression-total):
        raise ValueError('Nonnegativity identity does not hold')


def check_cover(equations, variables, inequalities, lower_bound_numerator, tree, depth=0):
    """Prove a lower bound on EVERY real point of a reconstructed polynomial set.

    sign splits cover h>=0 and h<=0, including their common interface.
    factor splits require (g*h)^m in the ideal and cover g=0 OR h=0.
    Leaves prove the bound, or contradiction -1>=0. Empty sample lists and
    point evaluations have no proof rule. Depth is bounded, with failure
    rather than acceptance when the checker cannot establish an obligation.
    """
    if depth>64:raise ValueError('Cover depth limit exceeded')
    ideal=Ideal(equations,variables)
    for h in inequalities:qqpoly(h,variables)
    target=qqpoly(lower_bound_numerator,variables)
    rule=tree.get('rule')
    if rule in ('bound','empty'):
        if set(tree) not in ({'rule','terms'},{'rule','terms','multipliers'}):raise ValueError('Invalid leaf fields')
        check_nonnegative(ideal,inequalities,target.as_expr() if rule=='bound' else -1,tree['terms'],tree.get('multipliers'))
        return 1
    if rule=='sign':
        if set(tree)!={'rule','polynomial','positive','negative'}:raise ValueError('Incomplete sign cover')
        h=qqpoly(tree['polynomial'],variables)
        return (check_cover(equations,variables,[*inequalities,h],target,tree['positive'],depth+1)
                +check_cover(equations,variables,[*inequalities,-h],target,tree['negative'],depth+1))
    if rule=='factor':
        fields={'rule','left_factor','right_factor','power','left','right'}
        if set(tree) not in (fields,fields|{'multipliers'}):
            raise ValueError('Incomplete factor cover')
        g=qqpoly(tree['left_factor'],variables);h=qqpoly(tree['right_factor'],variables)
        if 'multipliers' in tree:
            power=tree['power']
            if type(power) is not int or not 1<=power<=32:raise ValueError('Invalid radical power')
            ideal.identity((g*h).as_expr()**power,tree['multipliers'])
        else:
            ideal.require_radical((g*h).as_expr(),tree['power'])
        return (check_cover([*equations,g],variables,inequalities,target,tree['left'],depth+1)
                +check_cover([*equations,h],variables,inequalities,target,tree['right'],depth+1))
    raise ValueError('Unsupported or unresolved cover rule')
