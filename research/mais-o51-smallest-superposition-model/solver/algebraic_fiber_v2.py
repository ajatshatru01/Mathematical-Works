"""Exact finite-fiber enumeration with terminating CAD fallback for all fibers."""
import sympy as sp
import z3
from exact_real_decision import decide
from disappearance_selector import read_value
from threshold_cells import tower,cells
from exact_event_cells import atom,both,either,negate,polynomials,truth
from progress_log import stage

def geometry(constraints,variables,enumeration_limit=8):
    points=[];blocked=[]
    for index in range(enumeration_limit+1):
        model=decide(constraints+blocked,{'fiber_points_found':len(points)})
        if model is None:return {'dimension':0 if points else -1,'count':len(points),'points':points,'method':'exact enumeration and unsatisfiability'}
        if index==enumeration_limit:break
        point=[model.eval(x,model_completion=True) for x in variables]
        points.append([x.sexpr() for x in point]);blocked.append(z3.Or(*[x!=y for x,y in zip(variables,point)]))
    return cad_geometry(constraints,variables)

def cad_geometry(constraints,variables):
    parameters={};nums=[];syms=[]
    shape=tuple(sp.Symbol(str(x)) for x in variables);lookup=dict(zip([str(x) for x in variables],shape))
    def arithmetic(e):
        if z3.is_rational_value(e):return sp.Rational(e.numerator_as_long(),e.denominator_as_long())
        if z3.is_algebraic_value(e):
            key=e.sexpr()
            if key not in parameters:
                symbol=sp.Symbol('fixed_algebraic_'+str(len(nums)));parameters[key]=symbol;syms.append(symbol);nums.append(read_value(key))
            return parameters[key]
        if z3.is_const(e) and e.decl().kind()==z3.Z3_OP_UNINTERPRETED:return lookup[str(e)]
        kind=e.decl().kind();args=[arithmetic(x) for x in e.children()]
        if kind==z3.Z3_OP_ADD:return sum(args)
        if kind==z3.Z3_OP_MUL:return sp.prod(args)
        if kind==z3.Z3_OP_SUB:return args[0]-sum(args[1:])
        if kind==z3.Z3_OP_UMINUS:return -args[0]
        if kind==z3.Z3_OP_POWER and args[1].is_Integer and args[1]>=0:return args[0]**args[1]
        if kind==z3.Z3_OP_DIV and not args[1].free_symbols:return args[0]/args[1]
        raise ValueError('Nonpolynomial fiber expression '+str(e))
    def formula(e):
        if z3.is_true(e):return both()
        if z3.is_false(e):return either()
        if z3.is_and(e):return both(*[formula(x) for x in e.children()])
        if z3.is_or(e):return either(*[formula(x) for x in e.children()])
        if z3.is_not(e):return negate(formula(e.arg(0)))
        rel={z3.Z3_OP_EQ:'=',z3.Z3_OP_LE:'<=',z3.Z3_OP_GE:'>=',z3.Z3_OP_LT:'<',z3.Z3_OP_GT:'>'}.get(e.decl().kind())
        if rel:return atom(arithmetic(e.arg(0))-arithmetic(e.arg(1)),rel)
        if e.decl().kind()==z3.Z3_OP_DISTINCT and e.num_args()==2:return atom(arithmetic(e.arg(0))-arithmetic(e.arg(1)),'!=')
        raise ValueError('Unsupported fiber Boolean expression '+str(e))
    body=both(*[formula(z3.simplify(c)) for c in constraints]);order=tuple(syms)+shape
    with stage('winning-fiber-CAD-projection',variables=len(shape),algebraic_coefficients=len(syms)):
        levels=tower(tuple(polynomials(body)),order)
    nodes=[]
    def visit(point,path,dimension):
        j=len(point)
        if j==len(order):
            if truth(body,order,point):nodes.append({'root_cell_indices':path,'dimension':dimension,'sample':[n.sexpr() for n in point[len(syms):]]})
            return
        for index,num,section in cells(levels[j],order[:j+1],point):visit(point+(num,),path+[index],dimension+int(not section))
    with stage('winning-fiber-CAD-lifting'):visit(tuple(nums),[],0)
    dimension=max((n['dimension'] for n in nodes),default=-1)
    return {'dimension':dimension,'count':'continuum' if dimension>0 else len(nodes),
            'points':[n['sample'] for n in nodes] if dimension<=0 else [],'cells':nodes,
            'method':'exact CAD','variable_order':list(map(str,order)),
            'fixed_algebraic_coefficients':[n.sexpr() for n in nums],
            'projection_levels':[[str(p) for p in level] for level in levels],
            'cell_semantics':'Indices are over the sorted union of distinct real roots of the level polynomials over each parent; odd indices are sections, even indices are sectors.'}
