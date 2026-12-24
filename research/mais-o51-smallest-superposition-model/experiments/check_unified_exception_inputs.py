"""Exact input exceptions and inexpensive model-level boundary checks."""
import argparse,json,sys,hashlib
from pathlib import Path
import sympy as sp
import z3
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import encode,resolve
from mais_classify import point
from algebraic_fiber_v2 import geometry
from progress_log import stage


def verify(checkpoint):
    x,y=sp.symbols('input_x input_y');checks=[]
    def spec(expressions,variables,box,coordinate=0):
        return {'equations':[encode(sp.Poly(e,*variables)) for e in expressions],'box':box,'coordinate':coordinate}
    roots=[('repeated_rational_root',spec([(x-1)**2],(x,),[['0','2']])),
           ('singular_isolated_tuple',spec([(x-1)**2+y*y],(x,y),[['0','2'],['-1','1']])),
           ('repeated_algebraic_root',spec([(x*x-2)**2],(x,),[['1','2']]))]
    for name,data in roots:
        with stage('exact-input-control',case=name):
            value,witness=resolve(data);result=point(['1/2','1',value],checkpoint)
        assert result['configurations']==4 and result['nonaxis_orbits']==0
        checks.append({'case':name,'selected_parameter':value,'configurations':4})
    bad=[('ambiguous_input',spec([x*x-1],(x,),[['-2','2']])),
         ('nonisolated_input',spec([x-1],(x,y),[['0','2'],['0','1']])),
         ('empty_input',spec([x*x+1],(x,),[['-2','2']]))]
    for name,data in bad:
        try:resolve(data)
        except ValueError:checks.append({'case':name,'rejected':True})
        else:raise AssertionError('Accepted '+name)
    model_cases=[('equal_importance_axes',['1/2','1','1'],4,1),
                 ('algebraic_sparsity_axes',['[[2,0,-1],2]','1','1'],4,1),
                 ('algebraic_importance_axes',['1/2','[[1,0,-2],2]','1'],2,2),
                 ('finite_participation_axis_region',['3/5','1/50','1/1000000'],2,1),
                 ('dual_participation_axis_region',['3/5','50','1/20000'],2,2),
                 ('sparse_axis_region',[str(1-sp.Rational(1,2**60)),str(sp.Rational(1,100*2**60)),str(sp.Rational(1,2**130))],2,1)]
    for name,arguments,count,feature in model_cases:
        with stage('model-exception-control',case=name):result=point(arguments,checkpoint)
        assert result['configurations']==count and result['nonaxis_orbits']==0
        if count==2:assert all(row['weights'][2-feature]=='0' for row in result['axes'])
        checks.append({'case':name,'parameters':arguments,'configurations':count,'backend':result['backend']})
    for arguments in (['0','1','1'],['1/2','0','1'],['1/2','1','0']):
        try:point(arguments,checkpoint)
        except ValueError:pass
        else:raise AssertionError('Invalid parameters accepted')
    # This is a synthetic fiber test, NOT a claim of a continuous MAIS minimum.
    u,w=z3.Reals('fiber_u fiber_w')
    fiber=geometry([u==1,w>=0,w<=1],[u,w],enumeration_limit=1)
    assert fiber['dimension']==1 and fiber['count']=='continuum' and fiber['cells']
    print('PASSED',len(checks),'exact input/model cases; invalid domains rejected; continuous fiber retained',flush=True)
    return {'status':'verified exact input and model axis-region checks','checks':checks,
            'positive_dimensional_fiber_control':'synthetic continuum retained; no occurrence claim for MAIS',
            'scope_limits':['No non-axis equal-importance or coexistence selector validation here',
                            'Sparse test covers the certified axis subregion, not the participating sparse branch'],
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);p.add_argument('--checkpoint',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('unified-exception-input-validation'):
        result=verify(args.checkpoint);args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
