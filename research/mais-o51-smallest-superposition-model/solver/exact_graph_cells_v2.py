"""Self-contained exact quantified graph CAD, retaining exceptional fibers.

Each cell is identified by root indices over its parents plus the complete
projection tower. Samples are diagnostic, not replacements for entire cells.
"""
import sympy as sp
from exact_event_cells import prenex,simplify,free_symbols,polynomials,truth
from threshold_cells import tower,cells
from exact_root_input import encode
from progress_log import stage,emit

def partial_truth(body,order,point):
    """Only return a Boolean when independent of every remaining variable."""
    kind,args=body.kind,body.args
    if kind=='atom':
        return truth(body,order,point) if args[0].free_symbols<=set(order) else None
    if kind=='not':
        result=partial_truth(args[0],order,point)
        return None if result is None else not result
    if kind not in ('and','or'):raise ValueError('Quantifier in matrix')
    undecided=False
    for child in args:
        result=partial_truth(child,order,point)
        if result is None:undecided=True
        elif (kind=='and' and not result) or (kind=='or' and result):return result
    return None if undecided else kind=='and'

def decompose(formula,free=(),fixed=(),cuts=()):
    free=tuple(free);fixed=tuple(fixed)
    original,_=prenex(formula);bound=[x for _,x in original]
    if len(bound)!=len(set(bound)) or set(bound)&(set(free)|free_symbols(formula)):
        raise ValueError('Quantifier names must be globally fresh')
    if len(fixed)>len(free) or len(set(free))!=len(free):raise ValueError('Invalid free prefix')
    formula=simplify(formula);prefix,body=prenex(formula)
    order=free+tuple(x for _,x in prefix)
    if len(order)!=len(set(order)):raise ValueError('Repeated variable')
    polys=polynomials(body)|set(map(sp.expand,cuts))
    if set().union(*(p.free_symbols for p in polys))-set(order):raise ValueError('Undeclared variable')
    if any(p.free_symbols-set(free) for p in cuts):raise ValueError('Label cuts may only use free variables')
    if not order:return {'variable_order':[],'free_variables':[],'fixed_prefix':[],'projection_levels':[],
                         'cells':[{'root_cell_indices':[],'section_flags':[],'dimension':0,'sample':[],'truth':truth(body,(),())}]}
    with stage('graph-projection',free_variables=len(free),quantified_variables=len(prefix)):
        levels=tower(polys,order)
    rows=[]
    def decide(point):
        j=len(point)
        early=partial_truth(body,order[:j],point)
        if early is not None:return early
        if j==len(order):raise ArithmeticError('Undecided fully assigned matrix')
        quantifier=prefix[j-len(free)][0]
        children=(decide(point+(v,)) for _,v,_ in cells(levels[j],order[:j+1],point))
        return any(children) if quantifier=='exists' else all(children)
    def visit(point,path,sections):
        j=len(point)
        if j==len(free):
            rows.append({'root_cell_indices':path,'section_flags':sections,'dimension':sum(not x for x in sections),
                         'sample':[x.sexpr() for x in point],'truth':decide(point)})
            emit('graph-free-cell-resolved',completed=len(rows),dimension=rows[-1]['dimension'])
            return
        for index,num,section in cells(levels[j],order[:j+1],point):visit(point+(num,),path+[index],sections+[section])
    with stage('graph-lifting'):visit(fixed,[],[])
    return {'variable_order':list(map(str,order)),'free_variables':list(map(str,free)),
            'fixed_prefix':[x.sexpr() for x in fixed],
            'projection_levels':[[encode(sp.Poly(p,*order[:j+1])) for p in level] for j,level in enumerate(levels)],
            'cells':rows,'cell_semantics':'At each level odd indices are sections in the ordered distinct real roots of its specialized projection polynomials; even indices are intervening sectors. Nullified polynomials add no roots. All levels, including quantified levels, are retained.'}

def fiber_summary(bundle,base_dimensions):
    """Counts over each base cell, excluding the fixed algebraic prefix.

    A cylindrical cell contributes one point precisely when every coordinate
    after the base is a section. Any sector there gives continuum cardinality.
    """
    varying=len(bundle['free_variables'])-len(bundle['fixed_prefix'])
    if not 0<=base_dimensions<=varying:raise ValueError('Invalid base dimension count')
    groups={}
    for index,row in enumerate(bundle['cells']):
        key=tuple(row['root_cell_indices'][:base_dimensions])
        group=groups.setdefault(key,{'base_root_indices':list(key),'fiber_cells':[],'count':0,'dimension':-1})
        if not row['truth']:continue
        dimension=sum(not s for s in row['section_flags'][base_dimensions:])
        group['fiber_cells'].append(index);group['dimension']=max(group['dimension'],dimension)
        group['count']='continuum' if dimension>0 or group['count']=='continuum' else group['count']+1
    return list(groups.values())
