"""Rebuild the isolation systems from polygon integrals and attack the nine balances."""
import sympy as sp
import z3
from audit_polygon_loss import direct, check, s, a, b, z, q
from progress_log import stage, emit

r,h,k,T,w,L,C,m = sp.symbols('r h k T w L C m')
v = q/3-q**2/4
VARS = (r,h,k,T)
Q = sp.Rational


def rows(code):
    def terms(chart,signal,shift):
        loss = direct(chart).subs({a:signal/T,z:-1/T,b:(1-shift)/T})
        poly = sp.Poly(sp.cancel(T**2*(loss-q/3)), T)
        if poly.degree()!=1:
            raise ValueError('unexpected scale')
        return poly.nth(0), -poly.nth(1)
    aff = code=='++++'
    A,B = terms('++-+',1/r if aff else r,h)
    D,E = (v*(1+r**2),2*v*r) if aff else terms(code,1/r,k)
    polynomials = [T*B.diff(h)-A.diff(h)]
    if not aff:
        polynomials.append(T*E.diff(k)-D.diff(k))
    polynomials += [A+w*D+2*L-C*T**2,B+w*E-2*C*T]
    result = []
    for p in polynomials:
        support = {}
        for term in sp.Add.make_args(sp.cancel(p).expand()):
            ex = tuple(int(term.as_powers_dict().get(x,0)) for x in VARS)
            support[ex] = support.get(ex,0)+term.subs(dict.fromkeys(VARS,1))
        support = {e:sp.factor(c) for e,c in support.items() if sp.cancel(c)!=0}
        if (0,0,0,0) not in support:
            raise ValueError('absent constant')
        for coeff in support.values():
            for part in sp.cancel(coeff.subs(s,m/(1+m))).as_numer_denom():
                signs = {sp.sign(x) for x in sp.Poly(part,m,w,L,C).coeffs()}
                if signs not in ({1},{-1}):
                    raise ValueError(coeff)
        result.append(support)
    return result


def leaders(system,weights):
    def weight(e):
        return sum(x*y for x,y in zip(e,weights))
    return [set(e for e in f if weight(e)==max(map(weight,f))) for f in system]


def uncovered(system,known):
    weights = (1,*z3.Reals('x y z'))
    solver = z3.SolverFor('QF_LRA')
    flags = {}
    for i,f in enumerate(system):
        peak = z3.Real('peak'+str(i))
        for e in f:
            val = sum(u*v for u,v in zip(weights,e))
            solver.add(peak>=val)
            flags[i,e] = peak==val
        solver.add(z3.Sum([z3.If(flags[i,e],1,0) for e in f])>=2)
    for groups in known:
        solver.add(z3.Or([flag != (e in groups[i]) for (i,e),flag in flags.items()]))
    return solver.check()


def leading(f,group):
    return sum(f[e]*h**e[1]*k**e[2]*T**e[3] for e in group)


def exclude(code,kind,forms):
    E,*weak,P,R = forms
    if kind=='A':
        d = w*v if code=='++++' else q/3
        check(P-(d-C*T**2),'A value')
        check(R-(2*d-2*C*T),'A slope')
    elif kind=='B':
        check(P+h*E/4+s*q*h**3/12,'B')
    elif kind=='C':
        check(P+h*E/3-4*T*R/3-5*C*T**2/3,'C')
    elif kind=='D':
        F, = weak
        u,vv = q**2*h**4/12,q**2*k**2/2
        check(R-u-w*vv,'D slope')
        check(3*P+h*E+w*k*F-(1+4*T)*u-2*T*w*vv,'D')
        check(E.subs(T,-Q(1,2))-q*h**2*(s+q*h/6),'D strong')
        check(F.subs(T,-Q(1,2))-q*k*(k-q/2),'D weak')
        check(R.subs({h:-6*s/q,k:q/2})-108*s**4/q**2-w*q**4/8,'D contradiction')
    else:
        raise ValueError(kind)


def main():
    for code in ['++-+','++--','++++']:
        with stage('polygon-to-escape',chart=code):
            system = rows(code)
            y = -Q(2,3) if code=='++-+' else 0
            tests = [('A',0,y,1),('A',Q(1,2),y,1),('C',Q(4,5),y,Q(6,5))]
            if code=='++++':
                tests = [('A',-Q(2,3),0,1)]
            else:
                tests.append(('B',1,0,-1) if code=='++-+' else ('D',1,1,1))
            known = []
            for kind,x,y,t in tests:
                groups = leaders(system,(1,x,y,t))
                if any(len(g)<2 for g in groups) or groups in known:
                    raise ValueError(groups)
                known.append(groups)
                exclude(code,kind,[leading(f,g) for f,g in zip(system,groups)])
            if uncovered(system,known[:-1])!=z3.sat:
                raise ValueError('missing-pattern control failed')
            if uncovered(system,known)!=z3.unsat:
                raise ValueError('coverage failed')
            y0,b0,u = sp.symbols('y0 b0 u')
            change = {r:r,h:y0/r if code=='++++' else y0,k:(b0**2 if code=='++--' else b0)/r,T:u**2/r}
            degrees = []
            for f in system:
                p=sum(c*sp.prod(change[j]**n for j,n in zip(VARS,e)) for e,c in f.items())
                degrees.append(sp.Poly(sp.cancel(p).as_numer_denom()[0],r,y0,b0,u).total_degree())
            if degrees!={'++-+':[5,5,6,4],'++--':[5,4,6,4],'++++':[5,5,4]}[code]:
                raise ValueError(degrees)
            emit('verified',chart=code,balances=len(known),degrees=degrees)
            print(code,list(map(len,system)),len(known),degrees,'omission detected')
    print('SymPy',sp.__version__,'Z3',z3.get_version_string())


if __name__=='__main__':
    main()
