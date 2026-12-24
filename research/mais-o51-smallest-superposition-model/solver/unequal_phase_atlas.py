"""Exact phase-labelled cylindrical ray atlas, using the Milestone 5 selector.

This is the unrestricted projection path: no special-ray proof is substituted.
The complete parametric projection can be very large. JSON lines are emitted
only after the underlying exact selection has resolved the corresponding cell.
"""
import argparse
import json
import os
from itertools import groupby
from disappearance_selector import run
from progress_log import emit


def phase(row):
    """Attach geometric labels without merging distinct algebraic cells."""
    branches=[]
    for node in row.get('nonaxis',[]):
        branches.append({
            'strong_feature':node['strong_feature'],
            'chambers':node.get('physical_codes',node['codes']),
            'interfaces':node.get('physical_interfaces',node['interfaces']),
            'shape_root_indices':node['shape_cells'],
            'shape_variable_order':node.get('shape_variable_order',['r','h1','h2']),
            'dimension':node['dimension'],
        })
    nonaxis=row.get('nonaxis_orbits',0)
    return {'configurations':row['configurations'],'axis_configurations':row['axes'],
            'nonaxis_orbits':nonaxis,'winning_fibers':branches,
            'coexisting_distinct_nonaxis_orbits':nonaxis=='continuum' or nonaxis>1,
            'has_activation_interface':any(any(x['interfaces']) for x in branches)}


def atlas(sarg,iarg):
    """Group ordered penalty cells by their common (S,I) base cell.

    The parent root indices, with section equations from the selector, define
    regions exactly. Adjacent penalty sectors are deliberately not conflated:
    an extra CAD cut is not by itself a physical transition.
    """
    def base_key(row):
        return json.dumps([c for c in row.get('base_cells',[]) if c['variable']!='lambda'],sort_keys=True)
    for key,rows in groupby(run(sarg,iarg,'ray'),base_key):
        sequence=[]
        for row in rows:
            if os.environ.get('MAIS_RAY_CELLS_LOG'):
                with open(os.environ['MAIS_RAY_CELLS_LOG'],'a',encoding='utf-8') as partial:
                    partial.write(json.dumps(row)+'\n')
            emit('resolved_ray_cell',cell_indices=row.get('cells'),configurations=row['configurations'],
                 completed_cells_in_region=len(sequence)+1)
            cell=next((x for x in row.get('base_cells',[]) if x['variable']=='lambda'),
                      {'variable':'lambda','open_interval':['0','+infinity']})
            sequence.append({'penalty_cell':cell,'phase':phase(row),'exact_selector':row})
        yield {'parameter_cell':json.loads(key),'ordered_ray':sequence,
               'scope':'All positive penalties; root indices are over their parent cells.'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('S',help='rational, real algebraic JSON, or vary')
    p.add_argument('I',help='rational, real algebraic JSON, or vary')
    p.add_argument('--shape-order',help='lifting order, e.g. r,h2,h1 eliminates h1 first')
    args=p.parse_args()
    if args.shape_order:
        os.environ['MAIS_SHAPE_ORDER']=args.shape_order
    for row in atlas(args.S,args.I):
        print(json.dumps(row),flush=True)
