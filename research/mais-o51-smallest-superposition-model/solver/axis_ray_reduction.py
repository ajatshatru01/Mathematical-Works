"""Proved whole-ray axis reduction; includes the participation-bound equality."""
from critical_minimizer_graph import Classification,V,X,sign,a,t,b1,b2,lam
from exact_event_cells import atom,both,either
from threshold_cells import rational

def applicable(s,i):
    one=rational(1);q=one-s;v=q/rational(3)-q*q/rational(4)
    importance=i if i<=one else one/i
    bound=q*q*(one-rational(2).root(2)/rational(9))/(rational(54)*v)
    return importance<=rational(1)/rational(4) and importance<=bound

def graph(s,i):
    model=Classification();mu=(1-s)/2
    axes=both(atom(sign),atom(t),either(
        both(atom(1-i,'>='),atom(a-1),atom(b1),atom(b2-mu)),
        both(atom(i-1,'>='),atom(a),atom(b1-mu),atom(b2))))
    return both(model.domain(s,i,lam),model.axis(V,s,i),axes),(lam,V,*X),(lam,)
