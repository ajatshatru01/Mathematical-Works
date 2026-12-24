"""Checks and explicit output fields required by the completeness audit."""
import json

def attach_values(bundle,phases):
    offset=len(bundle['fixed_prefix'])
    for phase in phases:
        indices=set()
        for item in phase['winning_cells']:
            cell=bundle['cells'][item['graph_cell']]
            if not cell['truth'] or not cell['section_flags'][1]:
                raise ValueError('Minimum must be a true single-valued section')
            if item['kind']=='axis' and item['fiber_dimension']!=0:
                raise ValueError('Optimal axis cannot have a continuous fiber')
            indices.add(cell['root_cell_indices'][1])
        if len(indices)!=1:raise ValueError('Different minimum values in one penalty cell')
        phase['minimum_loss']={'kind':'root_section','graph':'winning_graph',
            'variable':bundle['free_variables'][offset+1],
            'parent_penalty_root_index':phase['penalty_root_index'],
            'section_index':indices.pop()}
    return phases

def signature(phase):
    labels={}
    for cell in phase['winning_cells']:
        label={k:cell[k] for k in ('kind','feature','strong_feature','physical_chambers') if k in cell}
        key=json.dumps(label,sort_keys=True);dimension=cell['fiber_dimension']
        entry=labels.setdefault(key,{'label':label,'dimension':-1,'orbits':0})
        entry['dimension']=max(entry['dimension'],dimension)
        entry['orbits']='continuum' if dimension>0 or entry['orbits']=='continuum' else entry['orbits']+1
    return {'configurations':phase['configurations'],'nonaxis_orbits':phase['nonaxis_orbits'],
            'axis_configurations':phase['axis_configurations'],
            'labels':[labels[key] for key in sorted(labels)]}

def annotate_boundaries(ordered):
    for j,row in enumerate(ordered):
        if row['penalty_cell']['kind']!='point':continue
        if not 0<j<len(ordered)-1:raise ValueError('Positive boundary missing a neighboring cell')
        triples=[signature(ordered[k]['phase']) for k in (j-1,j,j+1)]
        def changed(project):return len({json.dumps(project(s),sort_keys=True) for s in triples})>1
        row['boundary_audit']={
            'left':triples[0],'at':triples[1],'right':triples[2],
            'multiplicity_change':changed(lambda s:[s['configurations'],s['nonaxis_orbits'],s['axis_configurations']]),
            'label_change':changed(lambda s:[e['label'] for e in s['labels']]),
            'dimension_change':changed(lambda s:[(e['label'],e['dimension']) for e in s['labels']]),
            'semantics':'Exact fiber signatures and event predicates are separate. False exchange/activation flags do not certify that a boundary is physically trivial.'}
    return ordered

def disappearance(ordered):
    first=next((j for j,row in enumerate(ordered) if row['phase']['axis_configurations']),None)
    if first is None:raise ValueError('Missing large-penalty axis regime')
    cell=ordered[first]['penalty_cell']
    if cell['kind']=='open_interval':
        if cell['lower']!='0' or ordered[first]['phase']['nonaxis_orbits']!=0:
            raise ValueError('Missing disappearance boundary or impossible persistent coexistence')
        threshold='0'
    else:threshold=cell['value']
    count=ordered[first]['phase']['axis_configurations']
    for row in ordered[first+1:]:
        if row['phase']['axis_configurations']!=count or row['phase']['nonaxis_orbits']!=0:
            raise ValueError('Non-axis winner or missing axis above disappearance')
    return threshold
