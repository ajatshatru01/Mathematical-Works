"""Finite complete ray procedure: physical fibers plus exact ordered event sets.

General projection may be expensive. No partial result is called complete.
"""
import argparse,hashlib,json
from pathlib import Path
import sympy as sp
from critical_graph_ray import graph,summarize
from exact_graph_cells_v2 import decompose
from exact_classification_query import query
from exact_root_input import decode
from disappearance_selector import real_input,read_value,algebraic_text
from threshold_cells import roots,distinct,rational
from progress_log import stage,emit
from classification_contract import attach_values,annotate_boundaries,disappearance
from axis_ray_reduction import applicable as axis_ray_applicable,graph as axis_graph
from exact_event_cells import either
from critical_minimizer_graph import lam

def line_roots(bundle):
    j=len(bundle['fixed_prefix']);order=tuple(sp.Symbol(n) for n in bundle['variable_order'][:j+1])
    parent=tuple(map(read_value,bundle['fixed_prefix']))
    return distinct([r for p in bundle['projection_levels'][j] for r in roots(decode(p).as_expr(),order,parent)])

def line_index(root_list,sample):
    for j,r in enumerate(root_list):
        if sample==r:return 2*j+1
        if sample<r:return 2*j
    return 2*len(root_list)

def merge(ray_graph,phases,event_graphs):
    """Common exact refinement; retain event intervals as well as points."""
    ray_roots=line_roots(ray_graph);phase_by_index={p['penalty_root_index']:p for p in phases}
    event_roots={name:line_roots(b) for name,b in event_graphs.items()}
    truth_by_index={name:{row['root_cell_indices'][0]:row['truth'] for row in b['cells']} for name,b in event_graphs.items()}
    zero=rational(0);all_roots=distinct([zero]+[r for rs in [ray_roots,*event_roots.values()] for r in rs if r>zero]);result=[]
    def append(cell,sample):
        index=line_index(ray_roots,sample)
        if index not in phase_by_index:raise ValueError('Ray has an unresolved positive-penalty cell')
        events={name:truth_by_index[name][line_index(rs,sample)] for name,rs in event_roots.items()}
        result.append({'penalty_cell':cell,'phase':phase_by_index[index],'events':events})
    for j,left in enumerate(all_roots):
        if left>zero:append({'kind':'point','value':algebraic_text(left)},left)
        right=all_roots[j+1] if j+1<len(all_roots) else None
        append({'kind':'open_interval','lower':algebraic_text(left),'upper':algebraic_text(right) if right is not None else '+infinity'},
               (left+right)/rational(2) if right is not None else left+rational(1))
    return result

def run(sarg,iarg):
    parsed=[real_input(arg) for arg in (sarg,iarg)];parameters=[];prefix=[];fixed=[]
    if any(num is None for _,num in parsed):raise ValueError('Fixed exact ray parameters required')
    if not (rational(0)<parsed[0][1]<rational(1) and parsed[1][1]>rational(0)):raise ValueError('Invalid domain')
    axis_only=axis_ray_applicable(parsed[0][1],parsed[1][1])
    for name,(expr,num) in zip(('fixed_sparsity','fixed_importance'),parsed):
        if expr is None:expr=sp.Symbol(name,real=True);prefix.append(expr);fixed.append(num)
        parameters.append(expr)
    with stage('complete-ray-winning-fibers'):
        formula,order,cuts=(axis_graph if axis_only else graph)(*parameters)
        bundle=decompose(formula,tuple(prefix)+order,tuple(fixed),cuts)
        phases=attach_values(bundle,summarize(bundle))
    event_graphs={};requests=[(kind,0) for kind in ('tie','exchange','coexistence','nonisolated')]
    requests += [(kind,corner) for kind in ('interface','chamber-change') for corner in range(8)]
    for n,(kind,corner) in enumerate(requests):
        name=f'{kind}:{corner}' if kind in ('interface','chamber-change') else kind
        with stage('complete-ray-event-set',event_kind=name,completed=n,total=len(requests)):
            event_graphs[name]=(decompose(either(),tuple(prefix)+(lam,),tuple(fixed)) if axis_only else
                                query(kind,[sarg,iarg,'vary'],corner=corner)['graph'])
    ordered=annotate_boundaries(merge(bundle,phases,event_graphs))
    # Continuity of the value on positive penalties and monotonicity of the
    # axis regime imply that the first axis cell begins at disappearance.
    threshold=disappearance(ordered)
    return {'status':'resolved complete exact ray','parameters':[sarg,iarg],'winning_graph':bundle,'event_graphs':event_graphs,
            'backend':'proved participation-bound axis ray' if axis_only else 'all-72-chart exact graph',
            'axis_reduction_dependency':'results/milestone-5-unequal-participation.md' if axis_only else None,
            'ordered_ray':ordered,'disappearance_threshold':threshold,
            'reconstruction':'Nonaxis: (sqrt(a),interference_sign*t/sqrt(a),b1,b2) and simultaneous weight reversal. Axis: a=1 selects (1,0), a=0 selects (0,1), with graph biases, and simultaneous reversal. Root indices refer to the stored winning_graph tower.',
            'boundary_semantics':'All exact boundary fibers are retained, with left/at/right multiplicity, label and dimension comparisons. Named event predicates do not exhaust degenerate fiber changes. Persistent event intervals and continuous fibers are retained.'}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('S');p.add_argument('I');p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('complete-exact-ray'):
        result=run(args.S,args.I)
        result['source_hashes']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('complete_exact_ray_v4.py','axis_ray_reduction.py','classification_contract.py','critical_graph_ray.py','critical_graph_events.py','exact_classification_query.py','exact_graph_cells_v2.py','critical_minimizer_graph.py')}
        args.report.write_text(json.dumps(result,indent=2)+'\n')
