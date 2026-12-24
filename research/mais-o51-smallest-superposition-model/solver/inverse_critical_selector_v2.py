"""Exact point classification using inverse stationary maps and value descent."""
import argparse,json,sys,hashlib,platform
from pathlib import Path
import sympy as sp
import z3
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from check_unequal_stationary_maps import maps,w,L,s,d,f,g
from critical_value_selector import number,polynomial
from exact_real_decision import decide
from disappearance_selector import real_input,read_value
from algebraic_fiber_v2 import geometry
from progress_log import stage,emit

def build(arguments):
    parsed=[real_input(x) for x in arguments]
    if any(n is None for _,n in parsed):raise ValueError('Fixed exact parameters required')
    sn,iv,lv=[number(n) for _,n in parsed]
    if not z3.is_true(z3.simplify(z3.And(sn>0,sn<1,iv>0,lv>0))):raise ValueError('Invalid domain')
    Dv,Fv,Gv=z3.Reals('shape_d shape_f shape_g');q=z3.simplify(1-sn);v=z3.simplify(q/3-q*q/4)
    axis=z3.simplify(z3.If(iv<1,iv,1)*v);charts=[]
    for orientation in (0,1):
        m=z3.RealVal(1) if orientation==0 else iv
        wn=z3.simplify(iv if orientation==0 else 1/iv);ln=z3.simplify(lv/m)
        for code in ('++--','++-+','++++'):
            with stage('inverse-chart-build',orientation=orientation,chamber=code):
                data=maps(code);sub={}
                if parsed[0][0] is not None:sub[s]=parsed[0][0]
                if z3.is_rational_value(wn):sub[w]=sp.Rational(wn.numerator_as_long(),wn.denominator_as_long())
                if z3.is_rational_value(ln):sub[L]=sp.Rational(ln.numerator_as_long(),ln.denominator_as_long())
                env={d:Dv,f:Fv,g:Gv,s:sn,w:wn,L:ln}
                def convert(expr):
                    num,den=sp.fraction(sp.cancel(expr.subs(sub)))
                    coeff,factors=sp.factor_list(den)
                    if coeff<=0 or any(p!=d for p,k in factors):raise ArithmeticError('Unproved denominator sign')
                    return polynomial(sp.Poly(num,d,f,g,*[x for x in (s,w,L) if x not in sub]),env)
                # D,N,A_i,B_i themselves are polynomial in the ordered charts.
                def actual(expr):
                    expr=sp.cancel(expr.subs(sub));num,den=sp.fraction(expr)
                    if den.free_symbols:raise ArithmeticError('Unexpected rational component')
                    return polynomial(sp.Poly(expr,d,f,g,*[x for x in (s,w,L) if x not in sub]),env)
                DD,NN,KK=[actual(data[n]) for n in ('D','N','K')]
                BB=actual(data['B1']+w*data['B2'])
                fw=data['Us']-w*d*d*data['Uw']
                fl=2*data['N']*d*d*L-data['D']*(data['B1']+w*data['B2'])+data['N']*(data['A1']+w*data['A2'])
                tests=[Dv>0,Dv<1 if orientation==1 or code=='++--' else Dv<=1,Fv>0,Fv<1,
                       DD>0,NN>0,convert(data['Us'])<0,convert(data['Uw'])<0,convert(fw)==0,convert(fl)==0]
                if code=='++++':tests += [q*(DD-NN*Dv*Dv+NN*Dv)-2*NN*Dv>=0];variables=(Dv,Fv)
                else:
                    tests += [convert(data['E'])==0,Gv>0 if code=='++--' else Gv>=0,Gv<1];variables=(Dv,Fv,Gv)
                tests += [(m*KK-axis)*DD-m*NN*BB<=0,m*KK*DD-m*NN*BB>=0]
                # Necessary swap and unweighted reconstruction budget, independent of stationarity.
                Rs=(1-s)/3*data['D']**2-2*data['N']*data['D']*data['B1']+data['N']**2*data['A1']
                variance=(1-s)/3-(1-s)**2/4
                Rw=(variance if code=='++++' else (1-s)/3)*data['D']**2-2*data['N']*data['D']*data['B2']+data['N']**2*data['A2']
                tests += [(iv-1)*convert(Rw-Rs)<=0 if orientation==0 else (iv-1)*convert(Rs-Rw)<=0,
                          convert(variance*data['D']**2-Rs-Rw)>0]
                charts.append({'orientation':orientation,'code':code,'variables':variables,'tests':tests,
                               'D':DD,'N':NN,'K':KK,'B':BB,'m':m,'q':q})
    return charts,axis,(sn,iv,lv)

def select(arguments,checkpoint,enumeration_limit=8):
    charts,axis,parameters=build(arguments);best=axis;history=[];decisions=0
    for index,chart in enumerate(charts):
        while True:
            print('CHECK inverse chart',index+1,'of',len(charts),'completed decisions',decisions,'descents',len(history),flush=True)
            better=(chart['m']*chart['K']-best)*chart['D']-chart['m']*chart['N']*chart['B']<0
            model=decide(chart['tests']+[better],{'inverse_chart':index,'completed_decisions':decisions})
            decisions+=1
            if model is None:break
            val=z3.simplify(model.eval(chart['m']*(chart['K']-chart['N']*chart['B']/chart['D']),model_completion=True))
            if not (z3.is_rational_value(val) or z3.is_algebraic_value(val)):raise ArithmeticError('Nonalgebraic critical value')
            if not z3.is_true(z3.simplify(val<best)):raise ArithmeticError('Non-strict descent')
            best=val;history.append({'chart':index,'value':val.sexpr(),'shape':[model.eval(x).sexpr() for x in chart['variables']]})
            checkpoint.write_text(json.dumps({'status':'partial','upper_bound':best.sexpr(),'history':history,'decisions':decisions},indent=2)+'\n',encoding='utf-8')
            print('LOWER exact inverse critical value',len(history),flush=True)
    fibers=[];orbits=0
    for index,chart in enumerate(charts):
        equal=(chart['m']*chart['K']-best)*chart['D']-chart['m']*chart['N']*chart['B']==0
        with stage('winning-inverse-fiber',chart=index):geo=geometry(chart['tests']+[equal],chart['variables'],enumeration_limit)
        if geo['count']==0:continue
        orbits='continuum' if orbits=='continuum' or geo['count']=='continuum' else orbits+geo['count']
        solver=z3.SolverFor('QF_NRA');solver.add(*chart['tests'],equal)
        restored=[]
        for point in geo['points']:
            sub=[(x,number(read_value(y))) for x,y in zip(chart['variables'],point)]
            ev=lambda e:z3.simplify(z3.substitute(e,*sub))
            rho=ev(chart['N']/chart['D']);dd,ff=map(lambda x:number(read_value(x)),point[:2])
            weights=[z3.simplify(z3.Sqrt(rho)),z3.simplify(-dd*z3.Sqrt(rho))]
            if chart['code']=='++++':weak=chart['q']*(1-rho*dd*dd+rho*dd)/2
            else:
                gg=number(read_value(point[2]));weak=rho*dd*((1-dd)*gg if chart['code']=='++--' else 1-dd+dd*gg)
            biases=[rho*dd*ff,z3.simplify(weak)]
            if chart['orientation']:weights.reverse();biases.reverse()
            restored.append({'weights':[z3.simplify(x).sexpr() for x in weights],
                             'biases':[z3.simplify(x).sexpr() for x in biases],'also_include_simultaneous_weight_reversal':True,
                             'strong_feature':'equal' if z3.is_true(z3.simplify(dd==1)) else 1+chart['orientation']})
        fibers.append({'chart':index,'orientation':chart['orientation'],'chambers':['++-+',chart['code']],
                       'physical_chambers':list(reversed(['++-+',chart['code']])) if chart['orientation'] else ['++-+',chart['code']],
                       'geometry':geo,'complete_fiber_smt2':solver.to_smt2(),'isolated_orbits':restored,
                       'reconstruction':{'scale':z3.simplify(chart['N']/chart['D']).sexpr(),'coordinates':'a=rho,c=rho*d^2,b_strong=rho*d*f; b_weak=rho*d*(1-d)*g for ++--, rho*d*(1-d+d*g) for ++-+, q*(1-rho*d^2+rho*d)/2 for ++++; swap coordinates for orientation 1; include both simultaneous signs'}})
    axes=[];sn,iv,lv=parameters
    if z3.is_true(z3.simplify(best==axis)):
        mu=z3.simplify((1-sn)/2)
        for feature,condition in [(1,iv<=1),(2,iv>=1)]:
            if not z3.is_true(z3.simplify(condition)):continue
            for sign in (-1,1):axes.append({'weights':[str(sign),'0'] if feature==1 else ['0',str(sign)],
                                          'biases':['0',mu.sexpr()] if feature==1 else [mu.sexpr(),'0']})
    return {'status':'verified exact point classification','parameters':arguments,'minimum_loss':best.sexpr(),
            'axis_minimum':axis.sexpr(),'axes':axes,'nonaxis_orbits':orbits,
            'configurations':'continuum' if orbits=='continuum' else 2*orbits+len(axes),
            'winning_fibers':fibers,'critical_value_history':history,'descent_decisions':decisions}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('S','I','penalty'):p.add_argument(x)
    p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('inverse-critical-point-selector'):
        result=select([args.S,args.I,args.penalty],args.checkpoint)
        result.update(python=platform.python_version(),z3_version=z3.get_version_string(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('VERIFIED complete exact point selection',args.report,flush=True)
