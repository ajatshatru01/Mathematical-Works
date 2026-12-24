"""Focused singular/continuous fiber and standalone root-index output checks."""
import copy,hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_event_cells import atom,both,exists
from exact_graph_cells import decompose,fiber_summary
from exact_root_input import decode
from disappearance_selector import read_value
from threshold_cells import cells,rational
from progress_log import stage

def replay_paths(bundle):
    order=tuple(sp.Symbol(n) for n in bundle['variable_order'])
    levels=[[decode(p).as_expr() for p in level] for level in bundle['projection_levels']]
    assert len(levels)==len(order)
    for row in bundle['cells']:
        parent=tuple(map(read_value,bundle['fixed_prefix']));flags=[]
        for index in row['root_cell_indices']:
            j=len(parent);stack={i:(v,section) for i,v,section in cells(levels[j],order[:j+1],parent)}
            assert index in stack
            v,section=stack[index];parent+=v,;flags.append(section)
        assert flags==row['section_flags']
        assert all(a==read_value(b) for a,b in zip(parent,row['sample']))
        assert len(parent)==len(row['sample'])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    output=ROOT/'certificates/exact-graph-exceptional-fibers-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    p,x,y=sp.symbols('penalty branch nuisance');records=[]
    cases=[('merged_repeated_branches',atom((x*x-p)**2),lambda n:2 if n>rational(0) else 1 if n==rational(0) else 0),
           ('continuous_exceptional_fiber',atom(p*x),lambda n:'continuum' if n==rational(0) else 1),
           ('degree_drop',atom(p*x*x+x-1),lambda n:0 if n<rational(sp.Rational(-1,4)) else 1 if n==rational(sp.Rational(-1,4)) or n==rational(0) else 2),
           ('quantified_competitor_selection',both(atom(x*x-1),exists((y,),both(atom(y-p),atom(x-y,'>=')))),lambda n:2 if n<=rational(-1) else 1 if n<=rational(1) else 0)]
    for name,formula,expected in cases:
        with stage('exact-graph-exception',case=name):
            result=decompose(formula,(p,x));replay_paths(result);summary=fiber_summary(result,1)
            for group in summary:
                sample=next(r['sample'][0] for r in result['cells'] if r['root_cell_indices'][:1]==group['base_root_indices'])
                assert group['count']==expected(read_value(sample))
            bad=copy.deepcopy(result);bad['projection_levels']=[]
            try:replay_paths(bad)
            except AssertionError:pass
            else:raise AssertionError('Missing projection accepted')
            records.append({'case':name,'graph':result,'fibers':summary,'false_missing_projection_rejected':True})
    output.write_text(json.dumps({'status':'verified backend controls','scope':'Singular/merged/continuous algebraic fibers and self-contained output. These are synthetic controls, not claims that each event occurs in MAIS.','records':records,
        'source_hashes':{str(path.relative_to(ROOT)).replace('\\','/'):hashlib.sha256(path.read_bytes()).hexdigest() for path in [Path(__file__),ROOT/'solver/exact_graph_cells.py']}},indent=2)+'\n')
    print('VERIFIED four exceptional graph controls and four false reports rejected',flush=True)
