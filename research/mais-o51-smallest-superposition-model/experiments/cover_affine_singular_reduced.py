"""Bounded exact Bernstein exclusion with explicit unresolved leaves."""
import json,sys,hashlib,time
from pathlib import Path
import sympy as sp
import numpy as np
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from integer_bernstein_cover import coefficients,packed,packed_halves
from progress_log import stage,emit

def run(max_nodes=6000,max_depth=24):
    input_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    data=json.loads(input_path.read_text());maps={k:tuple(map(decode,v)) for k,v in data['rational_maps'].items()}
    q,d,h=maps['scale'][0].gens;gens=(q,d,h);P=lambda x:sp.Poly(x,*gens)
    factors=[decode(r['polynomial']) for r in data['fold_factors']]
    fold=max(factors,key=lambda p:p.total_degree());H9=next(p for p in factors if p.total_degree()==9)
    D=maps['scale'][1];ni,di=maps['importance']
    assert di==P(2*d*(3*q-4))*H9
    assert maps['penalty'][1]==P(48*d*(d*d*h**3*q-3))*H9
    assert maps['axis_gap_1'][1]==P(24*d)*D
    assert maps['axis_gap_2'][1]==P(24)*D*H9
    assert maps['swap_gap'][1]==P(24*d*(3*q-4))*D*D*H9
    with stage('build-cusp-and-interference-polynomials'):
        td,th=map(decode,data['importance_tangent'])
        tangent=lambda p:td*p.diff(d)+th*p.diff(h)
        cusp=tangent(fold)
        n,c=maps['scale'];interference=td*(n*c+P(d)*(n.diff(d)*c-n*c.diff(d)))+th*P(d)*(n.diff(h)*c-n*c.diff(h))
        polys={'positive_H9':H9,'positive_D':D,'negative_importance_num':ni,'negative_penalty_num':maps['penalty'][0],
               'weak':maps['weak_feasibility'][0],'axis1':maps['axis_gap_1'][0],'axis2':maps['axis_gap_2'][0],
               'swap_num':maps['swap_gap'][0],'fold':fold,'cusp':cusp,'interference_derivative':interference}
        # Remove only strictly positive open-cube monomials q,d,h,1-q,1-d,1-h.
        for name,p in list(polys.items()):
            for factor in (q,d,h,1-q,1-d,1-h):
                fp=P(factor)
                while not p.is_zero:
                    quotient,remainder=sp.div(p,fp)
                    if not remainder.is_zero:break
                    p=quotient
            polys[name]=p
    tables={}
    for i,(name,p) in enumerate(polys.items()):
        with stage('initial-bernstein-table',polynomial=name,completed=i,total=len(polys),degrees=p.degree_list()):
            tables[name]=packed(coefficients(p,[(0,1)]*3))
    def witness(t):
        bounds={k:(int(lo.min()),int(hi.max())) for k,(lo,hi) in t.items()}
        for k in ('positive_H9','positive_D'):
            if bounds[k][1]<=0:return k+'<=0'
        for k in ('negative_importance_num','negative_penalty_num'):
            if bounds[k][0]>=0:return k+'>=0'
        if bounds['weak'][1]<0:return 'weak<0'
        for k in ('axis1','axis2'):
            if bounds[k][0]>0:return k+'>0'
        if bounds['swap_num'][1]<0:return 'swap_num<0'
        nonzero=lambda k:bounds[k][0]>0 or bounds[k][1]<0
        if nonzero('fold'):return 'fold_nonzero'
        if bounds['weak'][0]>0 and nonzero('cusp') and nonzero('interference_derivative'):return 'interior_nonminimum_fold'
        return None
    # Independent false-claim guard for the local sign evaluator.
    fake={k:(np.array([-1]),np.array([1])) for k in tables}
    assert witness(fake) is None
    fake['axis1']=(np.array([1]),np.array([1]));assert witness(fake)=='axis1>0'
    stack=[('',tables)];leaves=[];nodes=0;unresolved=[];started=time.monotonic()
    while stack:
        path,t=stack.pop();nodes+=1;reason=witness(t)
        if reason:leaves.append({'path':path,'reason':reason})
        elif len(path)>=max_depth or nodes>=max_nodes:
            unresolved.append(path)
            if nodes>=max_nodes:
                unresolved.extend(p for p,_ in stack);stack.clear()
        else:
            axis=len(path)%3
            pairs={k:packed_halves(v,axis) for k,v in t.items()}
            stack.append((path+'1',{k:v[1] for k,v in pairs.items()}))
            stack.append((path+'0',{k:v[0] for k,v in pairs.items()}))
        if nodes%200==0:emit('bernstein-cover-progress',visited=nodes,excluded=len(leaves),unresolved=len(unresolved),pending=len(stack),elapsed_seconds=time.monotonic()-started)
    # Exact Kraft sum certifies that no dyadic box was silently dropped.
    total=sum((sp.Rational(1,2**len(r['path'])) for r in leaves),sp.S.Zero)+sum((sp.Rational(1,2**len(p)) for p in unresolved),sp.S.Zero)
    assert total==1
    return {'status':'complete exclusion' if not unresolved else 'partial exclusion; unresolved boxes retained',
            'scope':'Affine interior and activation seam necessary conditions; no claim for other chambers',
            'visited_nodes':nodes,'excluded_leaves':leaves,'unresolved_paths':unresolved,
            'split_rule':'axis=depth mod 3, 0=lower half, 1=upper half; root open cube (q,d,h) in (0,1)^3',
            'polynomials':{k:encode(p) for k,p in polys.items()},'false_sign_claim_rejected':True,'dyadic_volume_sum':str(total),
            'input_sha256':hashlib.sha256(input_path.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'experiments/output/affine-singular-cover-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    result=run();out.write_text(json.dumps(result,indent=2)+'\n');print(result['status'],result['visited_nodes'],len(result['unresolved_paths']),flush=True)
