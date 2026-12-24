"""Exact Bernstein separation using LP-proposed, integer-verified multipliers."""
import numpy as np
from scipy.optimize import linprog
from integer_bernstein_cover import coefficients,packed,packed_halves


def separates(arrays):
    bounds=[]
    for lo,hi in arrays:
        n=int(abs(lo).max()).bit_length()-39
        bounds.append((lo>>n if n>0 else lo<<(-n)).ravel())
    integers=np.stack(bounds)
    values=integers.astype(float)/(1<<39)
    count=len(bounds)
    # Add a violated coefficient vector at each step. The LP supplies hints.
    rows=[values[:,0]]
    objective=np.zeros(count+1);objective[-1]=-1
    for _ in range(18):
        constraints=np.column_stack((-np.stack(rows),np.ones(len(rows))))
        proposal=linprog(objective,A_ub=constraints,b_ub=np.zeros(len(rows)),
                         A_eq=[[*np.ones(count),0]],b_eq=[1],bounds=[(0,1)]*count+[(-2,2)],
                         method="highs")
        if not proposal.success or proposal.x[-1]<=1e-10:
            return False
        weights=proposal.x[:-1]
        approx=np.einsum("i,ij->j",weights,values)
        worst=int(np.argmin(approx))
        if approx[worst]>0:
            coeff=np.clip(np.rint(weights*(1<<20)),0,1<<20).astype(np.int64)
            # Floors in the integer lower tables preserve validity. The sum
            # bound and the 39-bit entries keep every partial sum in int64.
            if int(coeff.sum())<1<<22 and (coeff@integers).min()>0:
                return True
            return False
        rows.append(values[:,worst])
    return False


def cover(tests,box):
    tests=[t for t in tests if not t.is_zero]
    degree=tuple(max(t.degree(x) for t in tests) for x in tests[0].gens)
    tables=[packed(coefficients(t,box,degrees=degree)) for t in tests]
    def visit(tables,region,depth):
        if any(low.min()>0 for low,high in tables):
            return 1
        active=[pair for pair in tables if pair[1].max()>0]
        if not active or depth>=64:
            raise ValueError(f"Unresolved comparison {region}")
        if len(active)>1 and separates(active):
            return 1
        scores=[max(np.abs(np.diff(low,axis=j)).max()/max(1,np.abs(low).max())
                    if low.shape[j]>1 else 0 for low,hi in active) for j in range(len(box))]
        axis=int(np.argmax(scores))
        lo,hi=region[axis];mid=(lo+hi)/2
        return sum(visit(list(group),region[:axis]+[part]+region[axis+1:],depth+1)
                   for group,part in zip(zip(*(packed_halves(t,axis) for t in active)),[(lo,mid),(mid,hi)]))
    return visit(tables,list(box),0)
