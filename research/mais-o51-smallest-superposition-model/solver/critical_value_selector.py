"""Exact descending-critical-value selector with complete winning-fiber formulas.

No timeout is imposed. A solver 'unknown' is an unresolved computation, never
an optimum. Counting/dimension and ray-event extraction are separate stages.
"""
import argparse,json,sys,hashlib,platform
from pathlib import Path
from dataclasses import dataclass
import sympy as sp
import z3
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from check_unequal_parameter_rectangle import systems,importance,ell
from check_intermediate_disappearance import d,f,g,s
from disappearance_selector import real_input
from progress_log import stage,emit

def number(n):
    marker=z3.Real('parsed_exact_number')
    return z3.parse_smt2_string('(assert (= parsed_exact_number '+n.sexpr()+'))',decls={'parsed_exact_number':marker})[0].arg(1)

def polynomial(p,env):
    p=sp.Poly(p) if not isinstance(p,sp.Poly) else p
    out=z3.RealVal(0)
    for powers,c in p.terms():
        term=z3.RealVal(str(c))
        for x,k in zip(p.gens,powers):
            if k:term=term*env[x]**k
        out=out+term
    return z3.simplify(out)

@dataclass
class Chart:
    orientation:int
    code:str
    variables:tuple
    constraints:list
    K:object
    T:object
    B:object
    parameters:tuple

def build(sarg,iarg,larg):
    parsed=[real_input(x) for x in (sarg,iarg,larg)]
    if any(n is None for _,n in parsed):raise ValueError('Fixed rational or real-algebraic inputs required')
    values=[number(n) for _,n in parsed];sn,iv,lv=values
    if not z3.is_true(z3.simplify(z3.And(sn>0,sn<1,iv>0,lv>0))):raise ValueError('Invalid parameter domain')
    sub={x:p for x,(p,_) in zip((s,importance,ell),parsed) if p is not None}
    D,F,G,V=z3.Reals('shape_d shape_f shape_g critical_value')
    env={d:D,f:F,g:G,s:sn,importance:iv,ell:lv}
    q=1-sn;v=q/3-q*q/4;axis=z3.simplify(z3.If(iv<1,iv,1)*v)
    charts=[]
    for (orientation,code),row in systems().items():
        with stage('critical-chart-build',orientation=orientation,chamber=code):
            ps=[sp.Poly(p.as_expr().subs(sub),d,f,g,*[x for x in (s,importance,ell) if x not in sub]) for p in row]
            K,T,B=[polynomial(p,env) for p in ps]
            active=(d,f) if code=='++++' else (d,f,g)
            eq=[polynomial(2*ps[2].diff(x)*ps[1]-ps[2]*ps[1].diff(x),env)==0 for x in active]
            tests=[D>0,D<=1 if orientation==0 else D<1,F>0,F<1,B>0,T>0,V>=0,V<=axis,
                   (K-V)*T-B*B==0,*eq]
            if code=='++--':tests += [G>0,G<1]
            elif code=='++-+':tests += [G>=0,G<1]
            else:tests += [q*(T-B*D*D+B*D)-2*B*D>=0]
            charts.append(Chart(orientation,code,(D,F) if code=='++++' else (D,F,G),tests,K,T,B,tuple(values)))
    return charts,V,axis

def decide(constraints,context):
    solver=z3.SolverFor('QF_NRA');solver.add(*constraints)
    with stage('exact-real-feasibility',**context):
        result=solver.check()
    emit('exact-real-decision',result=str(result),**context)
    if result==z3.unknown:raise RuntimeError('UNRESOLVED exact decision: '+solver.reason_unknown())
    if result==z3.unsat:return None
    model=solver.model()
    if not z3.is_true(model.eval(z3.And(*constraints),model_completion=True)):
        raise ArithmeticError('Returned model failed exact constraint evaluation')
    return model

def select(charts,V,axis,checkpoint=None):
    best=axis;history=[];queries=0
    for index,chart in enumerate(charts):
        while True:
            print('CHECK chart',index+1,'of',len(charts),'completed decisions',queries,'strict decreases',len(history),flush=True)
            model=decide(chart.constraints+[V<best],{'chart':index,'completed_decisions':queries,'strict_decreases':len(history)})
            queries+=1
            if model is None:break
            val=model.eval(V,model_completion=True)
            if not (z3.is_rational_value(val) or z3.is_algebraic_value(val)):raise ArithmeticError('Value is not an exact real algebraic numeral')
            if not z3.is_true(z3.simplify(val<best)):raise ArithmeticError('Descent is not strict')
            best=val
            history.append({'chart':index,'value':val.sexpr(),'shape':[model.eval(x,model_completion=True).sexpr() for x in chart.variables]})
            if checkpoint:checkpoint.write_text(json.dumps({'status':'partial','upper_bound':best.sexpr(),'history':history,'completed_decisions':queries},indent=2)+'\n',encoding='utf-8')
            print('LOWER exact critical value; descent',len(history),flush=True)
    fibers=[]
    for index,chart in enumerate(charts):
        # Formula describes the entire fiber, not just the displayed sample.
        formula=z3.simplify(z3.And(*[z3.substitute(c,(V,best)) for c in chart.constraints]))
        solver=z3.SolverFor('QF_NRA');solver.add(formula)
        fibers.append({'chart':index,'orientation':chart.orientation,'chambers':['++-+',chart.code],
                       'variables':[str(x) for x in chart.variables],'smt2':solver.to_smt2(),
                       'scale_expression':z3.simplify(chart.B/chart.T).sexpr(),
                       'reconstruction':'rho=B/T; strong weights (+sqrt(rho),-d*sqrt(rho)); strong bias rho*d*f; weak bias rho*d*(1-d+d*g) for ++-+, rho*d*(1-d)*g for ++--, q*(1-rho*d^2+rho*d)/2 for ++++; swap feature coordinates for orientation 1; include simultaneous sign reversal'})
    return {'status':'verified minimum and complete semialgebraic minimizing-fiber formulas',
            'minimum_loss':best.sexpr(),'axis_minimum':axis.sexpr(),'axes_minimize':z3.is_true(z3.simplify(best==axis)),
            'critical_value_descents':history,'decisions':queries,'winning_fiber_formulas':fibers,
            'scope':'Exact point value and full minimizer-set formulas. Fiber counts, dimensions and ray events are not computed by this command.'}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('S','I','penalty'):p.add_argument(name)
    p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('critical-value-selector'):
        charts,V,axis=build(args.S,args.I,args.penalty)
        result=select(charts,V,axis,args.checkpoint)
        result.update(parameters=[args.S,args.I,args.penalty],python=platform.python_version(),z3_version=z3.get_version_string(),
                      source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED exact point selection',args.report,flush=True)
