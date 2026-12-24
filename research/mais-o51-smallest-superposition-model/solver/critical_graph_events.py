"""Exact physical event predicates, including coexistence and nonisolated fibers.

Uses the conservative model-specific winner relation; it assumes neither
branch isolation nor a nonsingular Hessian. Closed-formula truth can be
resolved using exact_graph_cells.decompose, retaining the full CAD witness.
"""
from critical_minimizer_graph import Classification
from exact_event_cells import atom,both,either,negate,exists,forall

class PhysicalEvents:
    def __init__(self,model=None):self.model=model or Classification()

    def fresh(self,label,n=1):return self.model.fresh(label,n)

    @staticmethod
    def corners(x):
        sign,a,t,b1,b2=x
        return (b1,b1+a,b1+sign*t,b1+a+sign*t,
                a*b2,a*b2+t*t,a*(b2+sign*t),a*b2+t*t+sign*a*t)

    def near(self,x,s,i,l,side,corner=None,positive=True):
        if side not in (-1,1):raise ValueError('Side must be -1 or +1')
        eps,lp,value=self.fresh('limit',3);y=self.fresh('near_point',5)
        winner=self.model.winner(y,value,s,i,lp)
        if corner is not None:
            if not 0<=corner<8:raise ValueError('Invalid corner')
            winner=both(winner,atom(self.corners(y)[corner],'>=' if positive else '<'))
        delta=side*(lp-l)
        return forall((eps,),either(atom(eps,'<='),exists((lp,value,*y),both(
            atom(lp,'>'),atom(delta,'>'),atom(eps-delta,'>'),
            atom(eps*eps-sum((a-b)**2 for a,b in zip(x,y)),'>'),winner))))

    def event(self,kind,s,i,l,corner=0):
        value,=self.fresh('event_value');x=self.fresh('event_point',5)
        core=self.model.winner(x,value,s,i,l);bound=(value,*x)
        if kind=='interface':condition=atom(self.corners(x)[corner])
        elif kind=='chamber-change':
            condition=either(*(both(self.near(x,s,i,l,-1,corner,positive),self.near(x,s,i,l,1,corner,not positive)) for positive in (False,True)))
        elif kind in ('tie','exchange'):
            y=self.fresh('other_event_point',5);bound+=y
            condition=both(self.model.candidate(y,value,s,i,l),atom(sum((a-b)**2 for a,b in zip(x,y)),'>'))
            if kind=='exchange':condition=both(condition,self.near(x,s,i,l,-1),negate(self.near(x,s,i,l,1)),
                                                self.near(y,s,i,l,1),negate(self.near(y,s,i,l,-1)))
        elif kind=='coexistence':condition=self.model.axis(value,s,i)
        elif kind=='nonisolated':
            eps,=self.fresh('fiber_epsilon');y=self.fresh('fiber_neighbor',5)
            distance=sum((a-b)**2 for a,b in zip(x,y))
            condition=forall((eps,),either(atom(eps,'<='),exists(y,both(
                self.model.candidate(y,value,s,i,l),atom(distance,'>'),atom(eps*eps-distance,'>')))))
        else:raise ValueError('Unknown event type')
        return exists(bound,both(self.model.domain(s,i,l),core,condition))

    def closure(self,predicate,s,i,l):
        """Euclidean parameter closure, including zero-penalty boundary joins."""
        eps,ss,ii,ll=self.fresh('closure_parameter',4)
        return forall((eps,),either(atom(eps,'<='),exists((ss,ii,ll),both(
            atom(eps*eps-(ss-s)**2-(ii-i)**2-(ll-l)**2,'>'),predicate(ss,ii,ll)))))

    def phase(self,labels,axes,s,i,l):
        """Exact finite heterogeneous nonaxis orbit labels, with/without axes.

        Each label has strong_feature 1, 2 or 'equal' and two physical codes.
        Zero corners belong to '+'. Labels may repeat for distinct orbits.
        Continuous fibers are retained by the graph and `nonisolated` query.
        """
        value,av=self.fresh('phase_value',2);xs=[self.fresh('phase_point',5) for _ in labels]
        y=self.fresh('any_phase_point',5)
        requirements=[self.model.minimum(value,s,i,l),self.model.axis(av,s,i),atom(value-av,'=' if axes else '<')]
        for x,label in zip(xs,labels):
            strong=label['strong_feature'];codes=label['physical_chambers']
            if strong not in (1,2,'equal') or len(codes)!=2 or any(len(c)!=4 or set(c)-set('+-') for c in codes):
                raise ValueError('Invalid physical phase label')
            requirements.append(self.model.candidate(x,value,s,i,l))
            requirements.append(atom(x[1]*x[1]-x[2]*x[2],{1:'>',2:'<','equal':'='}[strong]))
            requirements.extend(atom(corner,'>=' if code=='+' else '<') for corner,code in zip(self.corners(x),''.join(codes)))
        requirements.extend(atom(sum((a-b)**2 for a,b in zip(x,yx)),'>') for j,x in enumerate(xs) for yx in xs[:j])
        covered=either(*(both(*(atom(a-b) for a,b in zip(y,x))) for x in xs))
        requirements.append(forall(y,either(negate(self.model.candidate(y,value,s,i,l)),covered)))
        return exists((value,av,*(a for x in xs for a in x)),both(*requirements))
