"""Exact polynomial predicates for unequal-importance phases and transitions.

--formula emits a reproducible first-order definition. Without it, the finite
CAD evaluator resolves truth cells. No event is reported from stationarity
alone, and no resource-limited computation is treated as a completed atlas.
"""
import argparse
from itertools import count
import json
import sympy as sp
from disappearance_selector import S,I,L,U,R,H,J,build,real_input
from exact_event_cells import Formula,atom,both,either,negate,exists,forall,solve


class Events:
    def __init__(self):
        self.serial=count()
        self.debt,self.charts=build(S,I,'ray')

    def fresh(self,label,n=1):
        return tuple(sp.Symbol(f'{label}_{next(self.serial)}',real=True) for _ in range(n))

    def domain(self,s,i,l):
        return both(atom(s,'>'),atom(1-s,'>'),atom(i,'>'),atom(1-i,'>'),atom(l,'>'))

    def tests(self,chart,x,u,s,i,l,relation='='):
        sub=dict(zip((S,I,L,U,R,H,J),(s,i,l,u,*x)))
        return both(*(atom(p.subs(sub,simultaneous=True),rel) for p,rel in chart.tests),
                    atom(chart.boundary.subs(sub,simultaneous=True),relation))

    def feasible(self,x,u,s,i,l,relation='='):
        return either(*(self.tests(c,x,u,s,i,l,relation) for c in self.charts))

    def winner(self,x,u,s,i,l):
        y=self.fresh('competitor',3)
        debt=self.debt.subs({S:s,I:i},simultaneous=True)
        return both(atom(u-debt,'>='),self.feasible(x,u,s,i,l),
                    negate(exists(y,self.feasible(y,u,s,i,l,'>'))))

    def corners(self,x):
        r,h,j=x
        return h-1,h+r-1,j-1,r*(j-1)+1

    def near_winners(self,x,s,i,l,side,corner=None,positive=True):
        """x is a limit of winners from the indicated side of the same ray."""
        eps,=self.fresh('epsilon')
        lp,up=self.fresh('near',2)
        y=self.fresh('near_shape',3)
        delta=side*(lp-l)
        condition=self.winner(y,up,s,i,lp)
        if corner is not None:
            condition=both(condition,atom(self.corners(y)[corner],'>=' if positive else '<'))
        return forall((eps,),either(atom(eps,'<='),exists((lp,up,*y),both(
            atom(lp,'>'),atom(delta,'>'),atom(eps-delta,'>'),
            atom(eps**2-sum((a-b)**2 for a,b in zip(x,y)),'>'),condition))))

    def event(self,kind,s=S,i=I,l=L,corner=0):
        u,=self.fresh('gain')
        x=self.fresh('shape',3)
        debt=self.debt.subs({S:s,I:i},simultaneous=True)
        core=both(self.domain(s,i,l),atom(u-debt,'>'),self.winner(x,u,s,i,l))
        if kind=='interface':
            event=atom(self.corners(x)[corner])
            bound=(u,*x)
        elif kind=='chamber-change':
            # Same limiting orbit, opposite one-sided corner labels. The zero
            # corner is assigned to the positive chamber, as in the selector.
            event=either(*(both(self.near_winners(x,s,i,l,-1,corner,positive),
                                self.near_winners(x,s,i,l,1,corner,not positive))
                           for positive in (False,True)))
            bound=(u,*x)
        elif kind in ('tie','exchange'):
            z=self.fresh('other_shape',3)
            event=both(self.feasible(z,u,s,i,l),atom(sum((a-b)**2 for a,b in zip(x,z)),'>'))
            if kind=='exchange':
                event=both(event,self.near_winners(x,s,i,l,-1),
                           negate(self.near_winners(x,s,i,l,1)),
                           self.near_winners(z,s,i,l,1),
                           negate(self.near_winners(z,s,i,l,-1)))
            bound=(u,*x,*z)
        else:
            raise ValueError(kind)
        return exists(bound,both(core,event))

    def phase(self,strong,codes,number,s=S,i=I,l=L):
        """Exactly number non-axis sign orbits, with the requested labels.

        Every orbit has these same labels; heterogeneous collections are read
        directly from unequal_phase_atlas. This predicate does not assert that
        any particular parameter region is nonempty.
        """
        if number<1 or strong not in (1,2):
            raise ValueError('positive orbit count and strong feature 1 or 2 required')
        chart=next(c for c in self.charts if c.codes==tuple(codes))
        u,=self.fresh('gain')
        xs=[self.fresh('shape',3) for _ in range(number)]
        y=self.fresh('any_shape',3)
        debt=self.debt.subs({S:s,I:i},simultaneous=True)
        requirements=[self.domain(s,i,l),atom(u-debt,'>')]
        for x in xs:
            requirements += [self.tests(chart,x,u,s,i,l),atom((1 if strong==1 else -1)*(x[0]-1),'>')]
        requirements += [atom(sum((a-b)**2 for a,b in zip(xs[j],xs[k])),'>')
                         for j in range(number) for k in range(j)]
        requirements += [negate(exists(y,either(self.feasible(y,u,s,i,l,'>'),both(
            self.feasible(y,u,s,i,l),*(atom(sum((a-b)**2 for a,b in zip(y,x)),'>') for x in xs)))))]
        return exists((u,*(a for x in xs for a in x)),both(*requirements))

    def closure_phase(self,strong,codes,number,s=S,i=I,l=L):
        """Euclidean closure, including I=1 and lambda=0 boundary joins."""
        eps,=self.fresh('epsilon')
        ss,ii,ll=self.fresh('parameter',3)
        return forall((eps,),either(atom(eps,'<='),exists((ss,ii,ll),both(
            atom(eps**2-(ss-s)**2-(ii-i)**2-(ll-l)**2,'>'),
            self.phase(strong,codes,number,ss,ii,ll)))))


def encode(formula):
    if formula.kind=='atom':
        return {'polynomial':str(formula.args[0]),'relation':formula.args[1]}
    if formula.kind in ('exists','forall'):
        return {formula.kind:list(map(str,formula.args[0])),'body':encode(formula.args[1])}
    return {formula.kind:[encode(a) for a in formula.args]}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=('interface','chamber-change','tie','exchange','phase','closure-phase'))
    p.add_argument('--S',default='vary')
    p.add_argument('--I',default='vary')
    p.add_argument('--penalty',default='vary')
    p.add_argument('--corner',type=int,choices=range(4),default=0)
    p.add_argument('--strong',type=int,choices=(1,2),default=1)
    p.add_argument('--codes',nargs=2,default=('++-+','++-+'))
    p.add_argument('--orbits',type=int,default=1)
    p.add_argument('--formula',action='store_true')
    args=p.parse_args()
    ev=Events()
    expressions=[];free=[];fixed=[]
    # Rational parameters are substituted; algebraic parameters are a fixed
    # lower CAD prefix, ahead of genuinely varying parameters.
    varying=[]
    for symbol,arg in ((S,args.S),(I,args.I),(L,args.penalty)):
        expr,num=real_input(arg)
        expressions.append(symbol if expr is None else expr)
        if expr is None:
            if num is None:
                varying.append(symbol)
            else:
                free.append(symbol);fixed.append(num)
    free+=varying
    if args.kind in ('phase','closure-phase'):
        method=ev.phase if args.kind=='phase' else ev.closure_phase
        formula=method(args.strong,args.codes,args.orbits,*expressions)
    else:
        formula=ev.event(args.kind,*expressions,corner=args.corner)
    if args.formula:
        print(json.dumps(encode(formula)))
    else:
        for result in solve(formula,free,fixed):
            print(json.dumps(result),flush=True)
