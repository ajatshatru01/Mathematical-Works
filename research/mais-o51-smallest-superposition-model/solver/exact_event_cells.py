"""Finite exact CAD evaluator for polynomial first-order event predicates.

The quantifier prefix uses distinct variables; no heuristic QE or numerical
truth decisions are used. Cost can be prohibitive for large event formulas.
"""
from dataclasses import dataclass
import sympy as sp
from threshold_cells import tower,cells,value,roots,rational

@dataclass(frozen=True)
class Formula:
    kind: str
    args: tuple

def atom(poly,rel='='):
    if rel not in ('=','!=','>','>=','<','<='):
        raise ValueError(rel)
    return Formula('atom',(sp.expand(poly),rel))

def both(*args):
    return Formula('and',tuple(args))

def either(*args):
    return Formula('or',tuple(args))

def negate(arg):
    return Formula('not',(arg,))

def exists(variables,arg):
    return Formula('exists',(tuple(variables),arg))

def forall(variables,arg):
    return Formula('forall',(tuple(variables),arg))

def prenex(formula,invert=False):
    """Move uniquely named quantifiers outward over the nonempty real field."""
    k,a=formula.kind,formula.args
    if k=='atom':
        return [],negate(formula) if invert else formula
    if k=='not':
        return prenex(a[0],not invert)
    if k in ('exists','forall'):
        q=('forall' if k=='exists' else 'exists') if invert else k
        prefix,body=prenex(a[1],invert)
        return [(q,x) for x in a[0]]+prefix,body
    if k not in ('and','or'):
        raise ValueError(k)
    q=('or' if k=='and' else 'and') if invert else k
    parts=[prenex(x,invert) for x in a]
    return [p for prefix,_ in parts for p in prefix],Formula(q,tuple(body for _,body in parts))

def polynomials(body):
    if body.kind=='atom':
        return {body.args[0]}
    return set().union(*(polynomials(x) for x in body.args))

def free_symbols(formula):
    if formula.kind=='atom':
        return formula.args[0].free_symbols
    if formula.kind in ('exists','forall'):
        return free_symbols(formula.args[1])-set(formula.args[0])
    return set().union(*(free_symbols(x) for x in formula.args))

def substitute(formula,sub):
    if formula.kind=='atom':
        return atom(formula.args[0].subs(sub,simultaneous=True),formula.args[1])
    if formula.kind in ('exists','forall'):
        safe={x:y for x,y in sub.items() if x not in formula.args[0]}
        return Formula(formula.kind,(formula.args[0],substitute(formula.args[1],safe)))
    return Formula(formula.kind,tuple(substitute(a,sub) for a in formula.args))

def simplify(formula):
    """Exact constant/linear elimination before projection; never drop a case."""
    k,a=formula.kind,formula.args
    if k=='atom':
        if not a[0].free_symbols:
            return Formula('and' if truth(formula,(),()) else 'or',())
        return formula
    if k in ('exists','forall'):
        variables=list(a[0]);body=simplify(a[1])
        if k=='exists':
            # An equality with a nonzero constant coefficient determines one
            # existential variable exactly. All other constraints are kept.
            changed=True
            while changed:
                changed=False
                items=body.args if body.kind=='and' else (body,)
                for eq in items:
                    if eq.kind!='atom' or eq.args[1]!='=':
                        continue
                    for x in variables:
                        p=sp.Poly(eq.args[0],x)
                        if p.degree()==1 and not p.LC().free_symbols:
                            replacement=-p.TC()/p.LC()
                            variables.remove(x)
                            body=simplify(substitute(body,{x:replacement}))
                            changed=True
                            break
                    if changed:
                        break
        variables=[x for x in variables if x in free_symbols(body)]
        return Formula(k,(tuple(variables),body)) if variables else body
    args=[simplify(x) for x in a]
    if k=='not':
        child=args[0]
        if child.kind in ('and','or') and not child.args:
            return Formula('or' if child.kind=='and' else 'and',())
        return negate(child)
    if k not in ('and','or'):
        raise ValueError(k)
    flat=[]
    for child in args:
        if child.kind==k:
            flat.extend(child.args)
        elif child.kind in ('and','or') and not child.args:
            return child
        else:
            flat.append(child)
    if k=='and':
        # Two opposite weak inequalities are precisely an equality.
        weak={x.args[0] for x in flat if x.kind=='atom' and x.args[1]=='>='}
        paired={p for p in weak if -p in weak}
        if paired:
            flat=[x for x in flat if not (x.kind=='atom' and x.args[1]=='>=' and x.args[0] in paired)]
            chosen=set()
            for p in paired:
                if -p not in chosen:
                    chosen.add(p);flat.append(atom(p))
    return flat[0] if len(flat)==1 else Formula(k,tuple(flat))

def truth(body,order,point):
    k,a=body.kind,body.args
    if k=='atom':
        sign=(value(a[0],order,point) if order else rational(a[0])).sign()
        return {'=':sign==0,'!=':sign!=0,'>':sign>0,'>=':sign>=0,'<':sign<0,'<=':sign<=0}[a[1]]
    if k=='not':
        return not truth(a[0],order,point)
    if k=='and':
        return all(truth(x,order,point) for x in a)
    if k=='or':
        return any(truth(x,order,point) for x in a)
    raise ValueError('Quantifier remained in matrix')

def solve(formula,free=(),fixed=()):
    """Yield truth-labelled free cells; fixed is an algebraic free prefix.

    Root indices describe entire parent cells, not just printed samples.
    Constant-false cells are retained so absence of events is certifiable.
    """
    original_prefix,_=prenex(formula)
    original_bound=[x for _,x in original_prefix]
    if (len(set(original_bound))!=len(original_bound) or free_symbols(formula)&set(original_bound)
            or set(free)&set(original_bound)):
        raise ValueError('Quantified variables must be fresh and correctly scoped')
    formula=simplify(formula)
    prefix,body=prenex(formula)
    if free_symbols(formula)&{x for _,x in prefix}:
        raise ValueError('A bound name is also used outside its scope')
    order=tuple(free)+tuple(x for _,x in prefix)
    if len(set(order))!=len(order):
        raise ValueError('Quantified variables must be globally fresh')
    polys=polynomials(body)
    if set().union(*(p.free_symbols for p in polys))-set(order):
        raise ValueError('Undeclared variable')
    if len(fixed)>len(free):
        raise ValueError('Fixed prefix too long')
    if not order:
        yield {'cells':[],'sample':[],'truth':truth(body,(),())}
        return
    levels=tower(polys,order)
    def decide(point):
        j=len(point)
        if j==len(order):
            return truth(body,order,point)
        q=prefix[j-len(free)][0]
        children=(decide(point+(pt,)) for _,pt,_ in cells(levels[j],order[:j+1],point))
        return any(children) if q=='exists' else all(children)
    def walk(point,path):
        j=len(point)
        if j==len(free):
            yield {'cells':path,'sample':[p.sexpr() for p in point],'truth':decide(point)}
            return
        stack=cells(levels[j],order[:j+1],point)
        for n,(idx,pt,section) in enumerate(stack):
            desc={'variable':str(order[j]),'index':idx}
            if section:
                desc['section']=pt.sexpr()
                desc['equations']=[str(p) for p in levels[j] if any(pt==r for r in roots(p,order[:j+1],point))]
            else:
                desc['interval']=[stack[n-1][1].sexpr() if n else '-infinity',
                                  stack[n+1][1].sexpr() if n+1<len(stack) else '+infinity']
            yield from walk(point+(pt,),path+[desc])
    yield from walk(tuple(fixed),[])
