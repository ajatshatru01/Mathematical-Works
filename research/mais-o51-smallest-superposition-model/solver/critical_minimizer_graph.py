"""Explicit all-chamber critical-value and minimizer graph for MAIS-O51.

This is the conservative specification: 72 physical stationary systems,
without the sign, bias or inverse-map reductions used by the fast solver.
--emit writes the exact formula; --solve actually performs root-cell selection.
Emitting a formula is not reported as a solved classification instance.
"""
import argparse,json,sys
from functools import lru_cache
from itertools import count
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from algebraic_candidates import critical_system,all_codes,S,I,lam,a,t,b1,b2
from exact_event_cells import atom,both,either,negate,exists,forall,solve,substitute
from disappearance_selector import real_input
from progress_log import stage,emit
V,sign=sp.symbols('value interference_sign',real=True)
X=(sign,a,t,b1,b2)


@lru_cache(None)
def systems():
    result=[]
    for index,(sg,c1,c2) in enumerate(all_codes(),1):
        with stage('physical-critical-system',completed=index-1,total=72,sign=sg,codes=[c1,c2]):
            result.append((sg,critical_system(sg,c1,c2)))
    return tuple(result)


class Classification:
    def __init__(self):self.serial=count()

    def fresh(self,label,n):
        return tuple(sp.Symbol(f'{label}_{next(self.serial)}',real=True) for _ in range(n))

    def domain(self,s,i,l):return both(atom(s,'>'),atom(1-s,'>'),atom(i,'>'),atom(l,'>'))

    def axis(self,z,s,i):
        v=(1-s)/3-(1-s)**2/4
        return either(both(atom(1-i,'>='),atom(z-i*v)),both(atom(i-1,'>='),atom(z-v)))

    def candidate(self,x,z,s,i,l):
        sub=dict(zip((S,I,lam,*X),(s,i,l,*x)));parts=[]
        for sg,data in systems():
            tests=[atom(x[0]-sg),atom(x[1],'>'),atom(x[2],'>')]
            tests += [atom(p.subs(sub,simultaneous=True)) for p in data['equations']]
            for rel in data['inequalities'][2:]:
                tests.append(atom((rel.lhs-rel.rhs).subs(sub,simultaneous=True),rel.rel_op))
            tests.append(atom((data['numerator']-z*data['denominator']).subs(sub,simultaneous=True)))
            parts.append(both(*tests))
        return either(*parts)

    def minimum(self,z=V,s=S,i=I,l=lam):
        av,=self.fresh('axis_value',1);zz,=self.fresh('smaller_value',1)
        xx=self.fresh('smaller_point',5);yy=self.fresh('attaining_point',5)
        return both(self.domain(s,i,l),exists((av,),both(self.axis(av,s,i),atom(av-z,'>='))),
                    either(self.axis(z,s,i),exists(yy,self.candidate(yy,z,s,i,l))),
                    negate(exists((zz,*xx),both(atom(z-zz,'>'),self.candidate(xx,zz,s,i,l)))))

    def winner(self,x=X,z=V,s=S,i=I,l=lam):
        return both(self.minimum(z,s,i,l),self.candidate(x,z,s,i,l))

    def superposition(self,s=S,i=I,l=lam):
        av,z=self.fresh('comparison_value',2);x=self.fresh('subaxis_point',5)
        return both(self.domain(s,i,l),exists((av,z,*x),both(self.axis(av,s,i),atom(av-z,'>'),self.candidate(x,z,s,i,l))))

    def threshold(self,c,s=S,i=I):
        upper,eps,near=self.fresh('threshold_test',3)
        no_larger=forall((upper,),either(atom(upper-c,'<='),negate(self.superposition(s,i,upper))))
        approached=forall((eps,),either(atom(eps,'<='),exists((near,),both(
            atom(c-near,'>='),atom(near-c+eps,'>'),self.superposition(s,i,near)))))
        return both(atom(s,'>'),atom(1-s,'>'),atom(i,'>'),atom(c,'>='),no_larger,
                    either(atom(c),approached))


def encode(formula):
    if formula.kind=='atom':return {'kind':'atom','polynomial':str(formula.args[0]),'relation':formula.args[1]}
    if formula.kind in ('exists','forall'):
        return {'kind':formula.kind,'variables':list(map(str,formula.args[0])),'body':encode(formula.args[1])}
    return {'kind':formula.kind,'arguments':[encode(x) for x in formula.args]}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('minimum','winner','superposition','threshold'))
    p.add_argument('--S',default='vary');p.add_argument('--I',default='vary');p.add_argument('--penalty',default='vary')
    out=p.add_mutually_exclusive_group(required=True);out.add_argument('--emit',type=Path);out.add_argument('--solve',type=Path)
    args=p.parse_args();target=args.emit or args.solve
    if target.exists():p.error('Fresh output required')
    with stage('critical-minimizer-graph',mode=args.mode):
        model=Classification()
        formula=(model.threshold(lam) if args.mode=='threshold' else getattr(model,args.mode)())
        free=[S,I,lam]+([V] if args.mode in ('minimum','winner') else [])+(list(X) if args.mode=='winner' else [])
        fixed=[];varying=[]
        for symbol,text in zip((S,I,lam),(args.S,args.I,args.penalty)):
            _,value=real_input(text)
            if value is None:varying.append(symbol)
            else:fixed.append((symbol,value))
        order=tuple(x for x,_ in fixed)+tuple(varying)+tuple(free[3:])
        if args.emit:
            target.write_text(json.dumps({'status':'formula only; root selection not executed','mode':args.mode,
                 'variable_order':list(map(str,order)),'fixed_prefix':[v.sexpr() for _,v in fixed],
                 'formula':encode(formula)},indent=2)+'\n',encoding='utf-8')
        else:
            with target.open('w',encoding='utf-8') as stream:
                for index,row in enumerate(solve(formula,order,tuple(v for _,v in fixed)),1):
                    stream.write(json.dumps(row)+'\n');stream.flush();emit('resolved-critical-graph-cell',completed=index)
