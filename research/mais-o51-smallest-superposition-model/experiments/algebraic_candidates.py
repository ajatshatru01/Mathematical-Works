"""Exact exhaustive critical-point systems, without conjectural sign exclusions.

Builds a polynomial numerator for each pair of activation chambers. This is a
system generator, not a real-root isolation or global CAD implementation.
"""
from itertools import product
import sympy as sp

S, I, lam = sp.symbols('S I lam', real=True)
a, t = sp.symbols('a t', positive=True)
b1, b2 = sp.symbols('b1 b2', real=True)
VARIABLES = (a,t,b1,b2)
POSITIVE_CODES = ('----','---+','--++','-+-+','-+++','++++')
NEGATIVE_CODES = ('----','-+--','-+-+','++--','++-+','++++')

def corner_values(alpha, z, b):
    return (b,alpha+b,z+b,alpha+z+b)

def chamber_F(sparsity, alpha, z, b, code):
    """Exact F on a closed corner-sign chamber; alpha>0, z!=0."""
    q=1-sparsity
    corners=corner_values(alpha,z,b)
    def p(j,k):
        return corners[j]**k if code[j]=='+' else sp.S.Zero
    ex2=(p(1,3)-p(0,3))/(3*alpha)
    exx=((p(1,3)-p(0,3))/3-b*(p(1,2)-p(0,2))/2)/alpha**2
    ey2=(p(2,3)-p(0,3))/(3*z)
    sq2=(p(3,4)-p(1,4)-p(2,4)+p(0,4))/(12*alpha*z)
    def J(d,lo,hi):
        return ((p(hi,4)-p(lo,4))/4-d*(p(hi,3)-p(lo,3))/3)/alpha**2
    sqx=(J(b+z,2,3)-J(b,0,1))/(2*z)
    return q/3+sparsity**2*p(0,2)+sparsity*q*(ex2-2*exx+ey2)+q**2*(sq2-2*sqx)

def numerator(sign, code1, code2):
    if sign not in (-1,1):
        raise ValueError('sign must be -1 or +1')
    c=t**2/a
    loss=chamber_F(S,a,sign*t,b1,code1)+I*chamber_F(S,c,sign*t,b2,code2)+2*lam*t**2
    D=12*a**3*t**5
    N=sp.cancel(D*loss).expand()
    assert sp.denom(N)==1
    sp.Poly(N,*VARIABLES,S,I,lam)  # Certify that denominator clearing succeeded.
    return N,D

def critical_system(sign, code1, code2):
    N,D=numerator(sign,code1,code2)
    equations=(a*sp.diff(N,a)-3*N,t*sp.diff(N,t)-5*N,sp.diff(N,b1),sp.diff(N,b2))
    inequalities=[a>0,t>0]
    for alpha,b,code in ((a,b1,code1),(t**2/a,b2,code2)):
        for value,symbol in zip(corner_values(alpha,sign*t,b),code):
            # Multiplying by a>0 clears the second coordinate's denominator.
            poly=sp.cancel(a*value)
            inequalities.append(poly>=0 if symbol=='+' else poly<=0)
    return dict(numerator=N,denominator=D,equations=equations,inequalities=tuple(inequalities))

def all_codes():
    for sign,codes in ((1,POSITIVE_CODES),(-1,NEGATIVE_CODES)):
        for code1,code2 in product(codes,repeat=2):
            yield sign,code1,code2

def verify():
    from exact_phase_certificates import exact_F
    sr=sp.Rational(2,5)
    checked=set()
    cases=0
    for ar in (sp.Rational(1,2),sp.Integer(2)):
        for zr in (sp.Integer(-1),sp.Integer(1)):
            knots=sorted({0,-ar,-zr,-ar-zr})
            biases=[knots[0]-1,knots[-1]+1]+knots+[(u+v)/2 for u,v in zip(knots,knots[1:])]
            for br in biases:
                code=''.join('+' if u>=0 else '-' for u in corner_values(ar,zr,br))
                val=sp.simplify(chamber_F(sr,ar,zr,br,code))
                assert sp.simplify(val-exact_F(sr,ar,zr,br))==0,(ar,zr,br,code)
                if br not in knots:
                    checked.add((int(sp.sign(zr)),code))
                cases+=1
    assert checked=={(sign,code) for sign,codes in ((1,POSITIVE_CODES),(-1,NEGATIVE_CODES)) for code in codes}
    print(f'VERIFIED exact integration at {cases} rational points covering all 12 open chambers and interfaces')
    count=0
    for sign,c1,c2 in all_codes():
        data=critical_system(sign,c1,c2)
        N,D=data['numerator'],data['denominator']
        for var,eq,mult in zip(VARIABLES,data['equations'],(a,t,sp.S.One,sp.S.One)):
            assert sp.cancel(mult*D*sp.diff(N/D,var)-eq)==0
        count+=1
    assert count==72
    print('VERIFIED 72 polynomial systems and derivative/denominator correspondence')
    print('No root isolation or parameter-space phase classification is asserted.')

if __name__=='__main__':
    verify()
