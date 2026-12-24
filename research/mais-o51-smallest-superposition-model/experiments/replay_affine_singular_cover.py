"""Replay every dyadic leaf, verify coverage, reject omitted or false leaves."""
import copy,json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from integer_bernstein_cover import coefficients,packed,packed_halves

def expected(data):
    m={k:tuple(map(decode,v)) for k,v in data['rational_maps'].items()};q,d,h=m['scale'][0].gens;P=lambda v:sp.Poly(v,q,d,h)
    factors=[decode(r['polynomial']) for r in data['fold_factors']];fold=max(factors,key=lambda p:p.total_degree())
    h9=next(p for p in factors if p.total_degree()==9);ni,di=m['importance'];n,c=m['scale']
    wd=ni.diff(d)*di-ni*di.diff(d);wh=ni.diff(h)*di-ni*di.diff(h)
    cusp=wh*fold.diff(d)-wd*fold.diff(h)
    tprime=wh*(n*c+P(d)*(n.diff(d)*c-n*c.diff(d)))-wd*P(d)*(n.diff(h)*c-n*c.diff(h))
    polys={'positive_H9':h9,'positive_D':c,'negative_importance_num':ni,'negative_penalty_num':m['penalty'][0],
           'weak':m['weak_feasibility'][0],'axis1':m['axis_gap_1'][0],'axis2':m['axis_gap_2'][0],
           'swap_num':m['swap_gap'][0],'fold':fold,'cusp':cusp,'interference_derivative':tprime}
    for k,p in list(polys.items()):
        for v in (q,d,h,1-q,1-d,1-h):
            while not p.is_zero:
                a,b=sp.div(p,P(v))
                if not b.is_zero:break
                p=a
        polys[k]=p
    return polys

def verify(report,polys):
    assert set(report['polynomials'])==set(polys)
    assert all(decode(report['polynomials'][k])==p for k,p in polys.items())
    leaves={r['path']:r['reason'] for r in report['excluded_leaves']};unresolved=set(report['unresolved_paths'])
    assert len(leaves)==len(report['excluded_leaves']) and len(unresolved)==len(report['unresolved_paths'])
    assert not leaves.keys() & unresolved
    paths=set(leaves)|unresolved
    for p in paths:
        assert set(p)<=set('01')
        assert all(p[:j] not in paths for j in range(len(p)))
    assert sum((sp.Rational(1,2**len(p)) for p in paths),sp.S.Zero)==1
    initial={k:packed(coefficients(p,[(0,1)]*3)) for k,p in polys.items()}
    seen=set()
    def visit(path,tables):
        if path in unresolved:seen.add(path);return
        if path in leaves:
            b={k:(int(lo.min()),int(hi.max())) for k,(lo,hi) in tables.items()};nz=lambda k:b[k][0]>0 or b[k][1]<0
            tests={**{k+'<=0':b[k][1]<=0 for k in ('positive_H9','positive_D')},
                   **{k+'>=0':b[k][0]>=0 for k in ('negative_importance_num','negative_penalty_num')},
                   'weak<0':b['weak'][1]<0,'axis1>0':b['axis1'][0]>0,'axis2>0':b['axis2'][0]>0,
                   'swap_num<0':b['swap_num'][1]<0,'fold_nonzero':nz('fold'),
                   'interior_nonminimum_fold':b['weak'][0]>0 and nz('cusp') and nz('interference_derivative')}
            assert tests.get(leaves[path],False),path;seen.add(path);return
        assert any(p.startswith(path) for p in paths)
        halves={k:packed_halves(v,len(path)%3) for k,v in tables.items()}
        for j in range(2):visit(path+str(j),{k:v[j] for k,v in halves.items()})
    visit('',initial);assert seen==paths

if __name__=='__main__':
    source=ROOT/'experiments/output/affine-singular-cover-v2.json';report=json.loads(source.read_text())
    map_path=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    assert hashlib.sha256(map_path.read_bytes()).hexdigest()==report['input_sha256']
    polys=expected(json.loads(map_path.read_text()));verify(report,polys)
    missing=copy.deepcopy(report);missing['excluded_leaves'].pop()
    try:verify(missing,polys)
    except AssertionError:pass
    else:raise AssertionError('Missing region accepted')
    false=copy.deepcopy(report);p=false['unresolved_paths'].pop();false['excluded_leaves'].append({'path':p,'reason':'fold_nonzero'})
    try:verify(false,polys)
    except AssertionError:pass
    else:raise AssertionError('False exclusion accepted')
    out=ROOT/'certificates/affine-singular-partial-cover-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    out.write_text(json.dumps({'status':'verified partial exclusion only','excluded_leaves':len(report['excluded_leaves']),
       'unresolved_leaves':len(report['unresolved_paths']),'full_dyadic_accounting':True,
       'false_missing_region_rejected':True,'false_exclusion_rejected':True,
       'scope':'Independent traversal and polynomial-reconstruction replay; not a complete affine exclusion',
       'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
       'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},indent=2)+'\n')
    print('VERIFIED partial cover; unresolved',len(report['unresolved_paths']),flush=True)
