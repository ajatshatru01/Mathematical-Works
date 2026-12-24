"""Exact ray output assembled from the established complete low-ray proof.

This adapter exposes proof dependencies. It is not a fresh unrestricted ray
search. Event roots are reconstructed and contracted, not read as decimals.
"""
import argparse,copy,hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from check_unequal_low_exchange import systems,S,I,d,f,g,ell
from check_unequal_internal_exchange import contraction
import check_unequal_affine_continuation as affine
from progress_log import stage,emit
Q=sp.Rational
NAMES={'ray':'unequal-low-complete-ray-v6.json','T':'unequal-low-exchange-v1.json',
       'A':'unequal-activation-transition-v2.json','band':'unequal-activation-band-v2.json',
       'upper':'unequal-activation-upper-ray-v2.json','C':'unequal-activation-ray-threshold-v1.json',
       'affine':'unequal-affine-continuation-v1.json'}


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def polynomial(p):
    return {'variables':list(map(str,p.gens)),
            'terms':[[list(exponents),str(coefficient)] for exponents,coefficient in p.terms()]}


def decode(p):
    variables=tuple(sp.Symbol(x) for x in p['variables'])
    return sp.Poly.from_dict({tuple(e):Q(c) for e,c in p['terms']},*variables)


def root_record(name,equations,data):
    center=list(map(Q,data['center']));radius=Q(data['radius'])
    with stage('ray-output-event-root',event_id=name):ratio=contraction(equations,center,radius)
    bad=center.copy();bad[-1]+=Q(1,10**6)
    try:contraction(equations,bad,radius)
    except ValueError:pass
    else:raise AssertionError('False event root accepted')
    encoded=list(map(polynomial,equations))
    # Sparse coefficient serialization avoids parsing enormous expanded strings.
    for original,stored in zip(equations,encoded):
        restored=decode(stored)
        assert restored.terms()==original.terms()
    emit('ray-output-event-completed',event_id=name)
    return {'variables':list(map(str,equations[0].gens)),'equations':encoded,
            'box':[[str(c-radius),str(c+radius)] for c in center],
            'parameter_coordinate':len(center)-1,'selection':'unique simultaneous real root in the closed box',
            'contraction_ratio':str(ratio),'false_root_rejected':True}


def build():
    records={};evidence={}
    for key,name in NAMES.items():
        path=ROOT/'certificates'/name;row=json.loads(path.read_text());assert row['status']=='verified'
        for source,sha in row.get('source_hashes',{}).items():assert digest(ROOT/source)==sha,source
        records[key]=row;evidence[key]={'path':'certificates/'+name,'sha256':digest(path)}
    assert records['band']['checker_sha256']==digest(ROOT/'experiments/check_unequal_transition_bands.py')
    for key,role in [('tie','T'),('activation','A'),('activation_band','band'),('upper_ray','upper'),('threshold','C')]:
        assert records['ray']['dependencies'][key]==evidence[role]['sha256']
    for owner,field,target in [('T','activation_sha256','A'),('band','transition_sha256','A'),
                               ('upper','activation_sha256','A'),('upper','threshold_sha256','C'),
                               ('upper','family_sha256','affine'),('upper','activation_band_sha256','band'),
                               ('C','affine_family_sha256','affine')]:
        assert records[owner][field]==evidence[target]['sha256']
    K,T,B=systems()[0,'++-+'];shape=(d,f,g)
    equations=[2*B.diff(x)*T-B*T.diff(x) for x in shape]
    xs=sp.symbols('x0:6');variables=(*xs,ell);joint=[];rows=[]
    for offset in (0,3):
        sub=dict(zip(shape,xs[offset:offset+3]))
        joint += [sp.Poly(p.as_expr().subs(sub),*variables) for p in equations]
        rows.append([sp.Poly(p.as_expr().subs(sub),*variables) for p in (K,T,B)])
    k0,t0,b0=rows[0];k1,t1,b1=rows[1]
    joint.append((k0-k1)*t0*t1-b0*b0*t1+b1*b1*t0)
    events={'T':root_record('T',joint,records['T']['proof_inputs']),
            'A':root_record('A',[sp.Poly(p.as_expr().subs(g,1),d,f,ell) for p in equations],records['A']['proof_inputs'])}
    e0,n0,v0=[z.subs({affine.s:S,d:0}) for z in (affine.E,affine.N,affine.V)]
    events['C']=root_record('C',[sp.Poly(e0,f,ell),sp.Poly(2*n0*ell-v0,f,ell)],records['C']['proof_inputs'])
    panels=[]
    for panel in records['ray']['panels']:
        panels.append({'penalty_band':panel['penalty_band'],
                       'branches':[{'branch':b['branch'],'root_box':b['inner_box']} for b in panel['branches']]})
    common={'variables':['d','f','g'],'equations':list(map(polynomial,equations)),
            'scale':str(B.as_expr()/T.as_expr()),'minimum_loss':str(K.as_expr()-B.as_expr()**2/T.as_expr()),
            'weights':['sqrt(rho)','-d*sqrt(rho)'],'biases':['rho*d*f','rho*d*(1-d+d*g)'],
            'physical_chambers':['++-+','++-+'],'strong_feature':1,'include_simultaneous_weight_reversal':True,
            'root_selection':{'panels':panels,'branch_meaning':{'0':'high','1':'low'},
                              'near_activation_band':records['band']['penalty_band'],
                              'near_activation_box':records['band']['branches']['common']['root_box'],
                              'physical_domain':['0<d<1','0<f<1','0<=g<1','rho>0']}}
    e,n,den,v,w=[sp.Poly(z.subs(affine.s,S),d,f) for z in (affine.E,affine.N,affine.D,affine.V,affine.W)]
    aff={'variables':['d','f'],'equations':[polynomial(e),polynomial(sp.Poly(2*n.as_expr()*ell-v.as_expr(),d,f,ell))],
         'scale':str(n.as_expr()/den.as_expr()),'minimum_loss':str(systems()[0,'++++'][0].as_expr()-systems()[0,'++++'][2].as_expr()**2/systems()[0,'++++'][1].as_expr()),
         'weights':['sqrt(rho)','-d*sqrt(rho)'],'biases':['rho*d*f',str((1-S)/2)+'*(1-rho*d^2+rho*d)'],
         'physical_chambers':['++-+','++++'],'strong_feature':1,'include_simultaneous_weight_reversal':True,
         'root_selection':{'domain':['0<d<=11/20','0<f<1'],'weak_feasibility':polynomial(w),
                           'weak_feasibility_relation':'>=0','selection':'unique root on the certified affine continuation'}}
    axis={'weights':['1','0'],'biases':['0',str((1-S)/2)],'minimum_loss':str(I*((1-S)/3-(1-S)**2/4)),
          'include_simultaneous_weight_reversal':True,'strong_feature':1,'physical_chambers':None}
    cells=[{'kind':'open','left':'0','right':'T','winners':['high'],'configurations':2},
           {'kind':'event','event':'T','event_type':'orbit_exchange','winners':['high','low'],'configurations':4},
           {'kind':'open','left':'T','right':'A','winners':['low'],'configurations':2},
           {'kind':'event','event':'A','event_type':'activation_change','winners':['affine'],'configurations':2},
           {'kind':'open','left':'A','right':'C','winners':['affine'],'configurations':2},
           {'kind':'event','event':'C','event_type':'continuous_disappearance','winners':['axis'],'configurations':2},
           {'kind':'open','left':'C','right':'+infinity','winners':['axis'],'configurations':2}]
    result={'schema':1,'status':'assembled exact ray from established certificates',
            'scope':'complete positive ray at the stated parameters; global exclusion inherited, no unrestricted selector comparison claimed',
            'parameters':{'S':str(S),'I':str(I)},'evidence':evidence,'events':events,'ordered_cells':cells,
            'families':{'common':common,'affine':aff,'axis':axis},
            'winner_definitions':{'high':{'family':'common','branch':0},'low':{'family':'common','branch':1},
                                  'affine':{'family':'affine'},'axis':{'family':'axis'}},
            'expression_semantics':'rho is the family scale; lambda in the equations is the normalized penalty. Multiply minimum_loss by physical_value_multiplier. Weights, biases and chamber labels are already in physical feature order.',
            'normalization':{'root_parameter_I':str(I),'physical_penalty_multiplier':'1','physical_value_multiplier':'1','swap_features':False},
            'activation_band':records['band']['penalty_band'],'upper_band':records['upper']['penalty_band'],
            'event_orbit_coordinates':{'T':{'high':['x0','x1','x2'],'low':['x3','x4','x5']},
                                       'A':{'affine':['d','f']},'C':{'axis':[]}}}
    validate(result);return result


def validate(record):
    events=record['events'];bounds=[]
    for name in ('T','A','C'):
        event=events[name];bounds.append(tuple(map(Q,event['box'][event['parameter_coordinate']])))
    assert 0<bounds[0][0]<bounds[0][1]<bounds[1][0]<bounds[1][1]<bounds[2][0]<bounds[2][1]
    cells=record['ordered_cells'];assert len(cells)==7
    assert [c.get('event') for c in cells if c['kind']=='event']==['T','A','C']
    assert [(c['left'],c['right']) for c in cells if c['kind']=='open']==[('0','T'),('T','A'),('A','C'),('C','+infinity')]
    for cell in cells:assert cell['configurations']==2*len(cell['winners']) and len(set(cell['winners']))==len(cell['winners'])
    assert cells[1]['winners']==['high','low'] and cells[3]['winners']==['affine'] and cells[5]['winners']==['axis']
    panels=record['families']['common']['root_selection']['panels']
    assert Q(panels[0]['penalty_band'][0])==0
    for p,n in zip(panels,panels[1:]):assert Q(p['penalty_band'][1])==Q(n['penalty_band'][0])
    for panel in panels:
        lo,hi=map(Q,panel['penalty_band']);assert lo<hi
        ids=[b['branch'] for b in panel['branches']];assert len(ids)==len(set(ids))
        if lo<bounds[0][1]:assert 0 in ids
        if hi>bounds[0][0]:assert 1 in ids
        for branch in panel['branches']:
            assert branch['branch'] in (0,1) and len(branch['root_box'])==3
            assert all(Q(a)<Q(b) for a,b in branch['root_box'])
    assert Q(panels[-1]['penalty_band'][1])==Q(record['activation_band'][0])
    assert Q(record['activation_band'][0])<bounds[1][0]<bounds[1][1]<Q(record['activation_band'][1])
    assert Q(record['upper_band'][0])==Q(record['activation_band'][1]) and Q(record['upper_band'][1])>bounds[2][1]
    # The tie coordinates describe distinct roots, not duplicate chamber labels.
    tie=events['T']['box'];assert Q(tie[0][0])>Q(tie[3][1])
    norm=record['normalization'];factor=Q(norm['physical_penalty_multiplier'])
    assert factor>0 and factor==Q(norm['physical_value_multiplier'])


def dual(record):
    out=copy.deepcopy(record);importance=Q(record['parameters']['I']);out['parameters']['I']=str(1/importance)
    for key in ('physical_penalty_multiplier','physical_value_multiplier'):
        out['normalization'][key]=str(Q(out['normalization'][key])/importance)
    out['normalization']['swap_features']=not out['normalization']['swap_features']
    for family in out['families'].values():
        family['weights'].reverse();family['biases'].reverse();family['strong_feature']=3-family['strong_feature']
        if family['physical_chambers'] is not None:family['physical_chambers'].reverse()
    validate(out);return out


def select_cell(record,penalty):
    if penalty in ('T','A','C'):return copy.deepcopy(next(c for c in record['ordered_cells'] if c.get('event')==penalty))
    value=Q(penalty)/Q(record['normalization']['physical_penalty_multiplier'])
    if value<=0:raise ValueError('Positive penalty required')
    before=0
    for name in ('T','A','C'):
        event=record['events'][name];lo,hi=map(Q,event['box'][event['parameter_coordinate']])
        if value<lo:break
        if value<=hi:raise ValueError('Exact event comparison needed; use the event root object or the general algebraic selector')
        before+=1
    return copy.deepcopy(record['ordered_cells'][2*before])


def select(record,penalty):
    """Return exact reconstruction recipes; event names denote their root objects.

    Rational inputs inside an event isolator explicitly require further exact
    comparison. They are never rounded to one side or equated to the event.
    """
    validate(record);cell=select_cell(record,penalty);winners=[]
    event=penalty if penalty in ('T','A','C') else None
    level=None if event else Q(penalty)/Q(record['normalization']['physical_penalty_multiplier'])
    for name in cell['winners']:
        definition=record['winner_definitions'][name];family=copy.deepcopy(record['families'][definition['family']])
        if event:
            family['root_selection']={'joint_root':record['events'][event],
                'shape_coordinate_mapping':dict(zip(family.get('variables',[]),record['event_orbit_coordinates'][event][name])),
                'normalized_penalty_coordinate':record['events'][event]['parameter_coordinate']}
        elif definition['family']=='common':
            selection=family['root_selection'];boxes=[]
            for panel in selection['panels']:
                lo,hi=map(Q,panel['penalty_band'])
                if lo<=level<=hi:
                    boxes += [b['root_box'] for b in panel['branches'] if b['branch']==definition['branch']]
            if not boxes:
                lo,hi=map(Q,selection['near_activation_band'])
                assert name=='low' and lo<=level<=hi
                boxes=[selection['near_activation_box']]
            family['root_selection']={'box':boxes[0],'selection':'unique physical stationary root in this box',
                                      'physical_domain':selection['physical_domain'],'fixed_normalized_penalty':str(level)}
        elif definition['family']=='affine':family['root_selection']['fixed_normalized_penalty']=str(level)
        winners.append({'name':name,'reconstruction':family})
    return {'status':'exact reconstruction from established certified ray','parameters':record['parameters'],
            'penalty':penalty,'cell':cell,'winners':winners,'normalization':record['normalization'],
            'proof_scope':record['scope']}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);p.add_argument('--dual',action='store_true')
    args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('certified-low-ray-output'):
        result=build()
        if args.dual:result=dual(result)
        result['assembler_sha256']=digest(Path(__file__))
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('ASSEMBLED exact complete ray with explicit inherited proof dependencies',args.report,flush=True)
