"""Resolve model-specific exact events, thresholds and finite phase joins.

Every successful output contains the full projection tower. No formula-only
output is labeled resolved. Costs of general quantified queries can be large.
"""
import argparse,hashlib,json
from pathlib import Path
import sympy as sp
from critical_minimizer_graph import Classification
from critical_graph_events import PhysicalEvents
from exact_graph_cells_v2 import decompose
from disappearance_selector import real_input
from progress_log import stage

def query(kind,arguments,labels=None,axes=False,corner=0):
    parameters=[];fixed=[];prefix=[];varying=[]
    for name,arg in zip(('query_S','query_I','query_lambda'),arguments):
        expr,num=real_input(arg)
        if expr is None:
            expr=sp.Symbol(name,real=True)
            if num is None:varying.append(expr)
            else:prefix.append(expr);fixed.append(num)
        parameters.append(expr)
    ev=PhysicalEvents();s,i,l=parameters
    if kind=='threshold':formula=ev.model.threshold(l,s,i)
    elif kind in ('phase','phase-closure'):
        if labels is None:raise ValueError('Phase labels required')
        predicate=lambda ss,ii,ll:ev.phase(labels,axes,ss,ii,ll)
        formula=predicate(s,i,l) if kind=='phase' else ev.closure(predicate,s,i,l)
    else:formula=ev.event(kind,s,i,l,corner)
    return {'status':'resolved exact classification query','kind':kind,'parameters':arguments,
            'requested_labels':labels,'requested_axes':axes,'requested_corner':corner,
            'graph':decompose(formula,tuple(prefix+varying),tuple(fixed))}

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=('threshold','phase','phase-closure','tie','exchange','interface','chamber-change','coexistence','nonisolated'))
    p.add_argument('S');p.add_argument('I');p.add_argument('penalty',help='Use vary for the full ordered event set or threshold coordinate')
    p.add_argument('--labels',type=Path,help='JSON list of finite nonaxis physical labels')
    p.add_argument('--axes',action='store_true');p.add_argument('--corner',type=int,choices=range(8),default=0)
    p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('exact-classification-query',kind=args.kind):
        result=query(args.kind,[args.S,args.I,args.penalty],json.loads(args.labels.read_text()) if args.labels else None,args.axes,args.corner)
        result['source_hashes']={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('exact_classification_query.py','critical_graph_events.py','critical_minimizer_graph.py','exact_graph_cells_v2.py')}
        args.report.write_text(json.dumps(result,indent=2)+'\n')
