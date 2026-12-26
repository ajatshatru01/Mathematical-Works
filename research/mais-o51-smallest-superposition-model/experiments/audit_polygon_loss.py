"""Exact independent integration audit for MAIS-O51. No generated proof inputs."""
from pathlib import Path
import sys
import sympy as sp
from algebraic_candidates import chamber_F, POSITIVE_CODES, NEGATIVE_CODES
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver"))
from progress_log import emit, stage

s, a, z, b = sp.symbols('s a z b')
q = 1-s
square = [(0, 0), (1, 0), (1, 1), (0, 1)]


def check(expr, message):
    if sp.cancel(expr) != 0:
        raise ValueError(message)


def active(x):
    return a*x[0]+z*x[1]+b


def cut(p, r):
    u = sp.cancel(active(p)/(active(p)-active(r)))
    return tuple(i+u*(j-i) for i, j in zip(p, r))


def excess(vertices):
    # Uniform simplex mean of (prediction-X)^2 - X^2 in the active region.
    def square_mean(v):
        n = len(v)
        return (sum(v)**2+sum(x*x for x in v))/sp.Integer(n*(n+1))
    return square_mean([active(p)-p[0] for p in vertices])-square_mean([p[0] for p in vertices])


def direct(code):
    bits = [code[i] == '+' for i in (0, 1, 3, 2)]
    f = q/3
    if bits[0]:
        f += s*s*b*b
    for j in (1, 3):
        if bits[0] or bits[j]:
            p, r = square[0], square[j]
            if not bits[0]:
                p = cut(p, r)
            elif not bits[j]:
                r = cut(p, r)
            f += s*q*sum(y-x for x, y in zip(p, r))*excess([p, r])
    polygon = []
    for i, p in enumerate(square):
        if bits[i-1] != bits[i]:
            polygon.append(cut(square[i-1], p))
        if bits[i]:
            polygon.append(p)
    for j in range(2, len(polygon)):
        p, r, t = polygon[0], polygon[j-1], polygon[j]
        det = (r[0]-p[0])*(t[1]-p[1])-(r[1]-p[1])*(t[0]-p[0])
        f += q*q*det*excess([p, r, t])/sp.Integer(2)
    return sp.cancel(f)


def main():
    with stage('false-claim-control'):
        # The wrong law omits the double atom.
        try:
            check(direct('++++')-s*s*b*b-chamber_F(s, a, z, b, '++++'), 'missing atom')
        except ValueError as error:
            if str(error) != 'missing atom':
                raise
        else:
            raise ValueError('accepted false law')
    count = seams = 0
    with stage('simplex-integration'):
        for sign, codes in [(1, POSITIVE_CODES), (-1, NEGATIVE_CODES)]:
            expected = set()
            for signal in (sp.Rational(1, 2), sp.Integer(1), sp.Integer(2)):
                levels = [0, signal, sign, signal+sign]
                knots = sorted(set(-x for x in levels))
                for bias in knots+[knots[0]-1, knots[-1]+1]+[(x+y)/sp.Integer(2) for x,y in zip(knots,knots[1:])]:
                    expected.add(''.join('+' if x+bias >= 0 else '-' for x in levels))
            if expected != set(codes):
                raise ValueError(expected)
            forms = {}
            for code in codes:
                forms[code] = direct(code)
                check(forms[code]-chamber_F(s, a, z, b, code), code)
                count += 1
                emit('scalar', completed=count, total=12)
            for i, left in enumerate(codes):
                for right in codes[:i]:
                    diff = [k for k in range(4) if left[k] != right[k]]
                    if len(diff) != 1:
                        continue
                    knot = [0, -a, -z, -a-z][diff[0]]
                    delta = forms[left]-forms[right]
                    for test in (delta, *[delta.diff(v) for v in (a,z,b)]):
                        check(test.subs(b,knot), (left,right))
                    seams += 1
            # When two middle corners coincide, all four closed codes meet.
            tie = -a if sign == 1 else 0
            group = ('---+', '--++', '-+-+', '-+++') if sign == 1 else ('-+--','-+-+','++--','++-+')
            for code in group[1:]:
                delta = forms[code]-forms[group[0]]
                for test in (delta, *[delta.diff(v) for v in (a,z,b)]):
                    check(test.subs({z:sign*a,b:tie}), ('double',code))
    with stage('boundary-witnesses'):
        v = q/3-q*q/4
        trial = direct('++-+').subs({a:sp.S.Half,z:-sp.S.Half,b:q/2})
        check(2*trial-v+q*s**4/6+q**2*s**4/8, 'symmetric trial')
        def loss(alpha, bias):
            return direct('++-+').subs({s:sp.Rational(3,5),a:alpha,z:-sp.Rational(63,100),b:bias})
        first = loss(sp.Rational(81,100),sp.Rational(9,100))
        second = loss(sp.Rational(49,100),sp.Rational(3,20))
        check(first-sp.Rational(15697,750000),'strong loss')
        check(second-sp.Rational(194913189,4201750000),'weak loss')
        gap = sp.Rational(21,250)-first-sp.Rational(9,10)*second-sp.Rational(63,100)**2/20
        check(gap-sp.Rational(372094489,252105000000), 'coexistence')
        h,r = sp.symbols('h r')
        half = direct('++-+').subs({a:r,z:-r,b:r*h,s:sp.S.Half})
        check(half.subs(r,sp.S.Half)-(sp.Rational(5,64)-h/8+3*h**2/32+h**3/12-h**4/64),'fixed scale')
        U = -25*h**4+200*h**3+750*h**2+400*h+137
        V = 25*h**4-100*h**3+150*h**2+500*h+275
        check(2*half+r**2/50-sp.Rational(1,3)-(U*r**2-V*r)/600,'variable scale')
        P = sp.Poly((U.diff(h)*V-2*U*V.diff(h))/100,h)
        check(P.as_expr()-(25*h**7-300*h**6-525*h**5+1750*h**4+201*h**3+672*h**2+1303*h-270),'elimination')
        if P.count_roots(sp.Rational(18,100),sp.Rational(19,100))!=1:
            raise ValueError('isolating interval')
        print('both double joins and half-slice equations verified')
    print('SymPy',sp.__version__,'scalar charts',count,'single-corner joins',seams,'trial identity verified, coexistence gap',gap,'missing atom rejected')


if __name__ == '__main__':
    main()
