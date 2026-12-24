"""General exact physical winner graph and self-contained ordered ray output.

This runs the conservative 72-chart procedure. No known-ray dispatch and no
claim of practical projection complexity. A report is written only on success.
"""
import argparse,hashlib,json
from pathlib import Path
import sympy as sp
from critical_minimizer_graph import Classification,X,V,lam,a,t,b1,b2,sign,ROOT
from exact_event_cells import atom,both,either
from exact_graph_cells_v2 import decompose,fiber_summary
from disappearance_selector import real_input,read_value
from threshold_cells import rational
from progress_log import stage

def graph(S,I):
    model=Classification();mu=(1-S)/2
    axes=both(atom(sign),atom(t),either(
        both(atom(1-I,'>='),atom(a-1),atom(b1),atom(b2-mu)),
        both(atom(I-1,'>='),atom(a),atom(b1-mu),atom(b2))))
    formula=both(model.minimum(V,S,I,lam),either(model.candidate(X,V,S,I,lam),both(model.axis(V,S,I),axes)))
    # These cuts make all printed feature/chamber labels constant on cells.
    corners=(b1,a+b1,sign*t+b1,a+sign*t+b1,
             a*b2,t*t+a*b2,a*(sign*t+b2),t*t+a*(sign*t+b2))
    return formula,(lam,V,*X),(lam,a*a-t*t,*corners)

def labels(sample):
    penalty,value,sg,aa,tt,bb,ee=map(read_value,sample);zero=rational(0)
    if sg==zero:return {'kind':'axis','feature':1 if aa>zero else 2}
    codes=[''.join('+' if n>=zero else '-' for n in row) for row in (
        (bb,bb+aa,bb+sg*tt,bb+aa+sg*tt),
        (ee,ee+tt*tt/aa,ee+sg*tt,ee+tt*tt/aa+sg*tt))]
    return {'kind':'nonaxis','strong_feature':1 if aa>tt else 2 if aa<tt else 'equal','physical_chambers':codes}

def summarize(bundle):
    result=[]
    for group in fiber_summary(bundle,1):
        if not group['fiber_cells']:continue
        first=bundle['cells'][group['fiber_cells'][0]];offset=len(bundle['fixed_prefix'])
        if read_value(first['sample'][offset])<=rational(0):continue
        rows=[];axis=0;nonaxis=0
        for index in group['fiber_cells']:
            row=bundle['cells'][index];label=labels(row['sample'][offset:]);dim=sum(not x for x in row['section_flags'][1:])
            rows.append({'graph_cell':index,'fiber_dimension':dim,**label})
            if label['kind']=='axis':axis+=2
            else:nonaxis='continuum' if dim>0 or nonaxis=='continuum' else nonaxis+1
        result.append({'penalty_root_index':group['base_root_indices'][0],
                       'penalty_is_section':first['section_flags'][0],'axis_configurations':axis,
                       'nonaxis_orbits':nonaxis,'configurations':'continuum' if nonaxis=='continuum' else axis+2*nonaxis,
                       'winning_cells':rows})
    return result

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('S');p.add_argument('I');p.add_argument('--report',type=Path,required=True)
    args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    parsed=[real_input(arg) for arg in (args.S,args.I)]
    if any(num is None for _,num in parsed):p.error('Fixed exact parameters required')
    if not (rational(0)<parsed[0][1]<rational(1) and parsed[1][1]>rational(0)):p.error('Invalid domain')
    parameters=[];symbols=[];fixed=[]
    for name,(expr,num) in zip(('fixed_sparsity','fixed_importance'),parsed):
        if expr is None:
            expr=sp.Symbol(name,real=True);symbols.append(expr);fixed.append(num)
        parameters.append(expr)
    S,I=parameters
    with stage('general-physical-ray'):
        formula,order,cuts=graph(S,I);bundle=decompose(formula,tuple(symbols)+order,tuple(fixed),cuts=cuts)
        report={'status':'resolved exact physical ray graph','parameters':[args.S,args.I],'graph':bundle,'ordered_ray':summarize(bundle),
                'reconstruction':'For nonaxis cells, w1=sqrt(a), w2=interference_sign*t/sqrt(a), biases b1,b2; include simultaneous reversal. Axis cells with a=1 give (1,0), with a=0 give (0,1), with the reported biases; include simultaneous reversal.',
                'boundary_semantics':'Every section is retained. CAD cuts may refine a phase; a cut alone is not claimed to be an orbit exchange or activation transition.',
                'source_hashes':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('critical_graph_ray.py','exact_graph_cells_v2.py','critical_minimizer_graph.py','threshold_cells.py')}}
        args.report.write_text(json.dumps(report,indent=2)+'\n')
