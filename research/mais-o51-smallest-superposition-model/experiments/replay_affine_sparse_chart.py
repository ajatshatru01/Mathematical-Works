"""Independent Horner substitution and full sparse-cover replay, with false claims."""
import json,hashlib,sys,copy
from pathlib import Path
from fractions import Fraction
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from replay_affine_singular_cover import expected
from integer_bernstein_cover import coefficients,packed,packed_halves
from replay_affine_exact_cover import positive
from progress_log import stage

def horner(p):
    q,d,h=p.gens;y,z=sp.symbols('y z');gens=(q,d,z);result=sp.Poly(0,*gens);base=sp.Poly(1-q*q*z,*gens)
    rows={}
    for (i,j,k),c in p.terms():rows.setdefault(k,{})[(i,j,0)]=c
    for k in range(p.degree(h),-1,-1):result=result*base+sp.Poly.from_dict(rows.get(k,{}),gens)
    return sp.Poly.from_dict({(i+j,j,k):c for (i,j,k),c in result.terms()},(q,y,z))

def accounting(rows,pending):
    paths=[r['path'] for r in rows]+pending;s=set(paths)
    assert len(s)==len(paths) and sum((Fraction(1,2**len(p)) for p in paths),Fraction(0))==1
    assert all(set(p)<=set('01') and all(p[:i] not in s for i in range(len(p))) for p in paths)
    return s

def run():
    mp=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';source=ROOT/'experiments/output/affine-sparse-chart-v1.json';data=json.loads(source.read_text())
    assert hashlib.sha256(mp.read_bytes()).hexdigest()==data['input_sha256'];original=expected(json.loads(mp.read_text()))
    for name,hashkey in [('affine-axis-saturation-v1.json','axis_saturation_sha256'),('affine-axis-gap-saturation-v2.json','gap_saturation_sha256')]:
        path=ROOT/'experiments/output'/name;assert hashlib.sha256(path.read_bytes()).hexdigest()==data[hashkey]
        records=json.loads(path.read_text())['records']
        if name.startswith('affine-axis-gap'):
            for row in records:original['gap_'+row['case']]=decode(row['necessary_nonpositive'])
        else:original['cusp']=decode(next(r for r in records if r['case']=='cusp')['final'])
    polys={}
    with stage('independent-Horner-chart-identities'):
        for name,row in data['records'].items():
            p=decode(row['polynomial']);restored=p
            for x,n in zip(p.gens,row['removed_positive_powers']):
                assert type(n) is int and n>=0
                restored*=sp.Poly(x,*p.gens)**n
            exact=horner(original[name]).set_domain(sp.QQ)
            assert restored.set_domain(sp.QQ)==exact and (restored+sp.Poly(1,*p.gens)).set_domain(sp.QQ)!=exact
            polys[name]=p
    F,G,W=polys['fold'],polys['cusp'],polys['weak'];q,y,z=F.gens;P=lambda v:sp.Poly(v,q,y,z)
    cases={'cusp':({'fold':F,'cusp':G,'combination':-442368*F-P(32*z-10-16*y)*G},{}),
           'zero_interference_derivative':({'fold':F,'derivative':polys['interference_derivative']},{}),
           'activation_seam':({'fold':F,'weak':W,'middle':-F-648*P(28-128*z)*W},
            {'axis1':polys['axis1'],'axis2':polys['axis2'],'low':576*polys['axis2']-F+2592*W,'high':polys['axis1']-24*W})}
    rp=ROOT/'experiments/output/affine-sparse-cover-v1.json';report=json.loads(rp.read_text());assert report['input_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
    assert set(cases)==set(report['cases']);counts={};false_face=False
    for label,(eq,ineq) in cases.items():
        with stage('independent-sparse-case-replay',case=label):
            row=report['cases'][label];assert not row['unresolved'];paths=accounting(row['excluded'],[])
            try:accounting(row['excluded'][1:],[])
            except AssertionError:pass
            else:raise AssertionError('Missing leaf accepted')
            leaves={r['path']:r['proof'] for r in row['excluded']};seen=set()
            initial={k:packed(coefficients(p,[(0,sp.Rational(5,256)),(0,1),(0,1)])) for k,p in {**eq,**ineq}.items()}
            def visit(path,t,ends):
                nonlocal false_face
                if path in leaves:
                    key,sign=leaves[path];assert key in t and sign in (-1,1) and (sign==1 or key in eq)
                    bound=t[key][0] if sign==1 else -t[key][1]
                    assert positive(bound,ends)
                    assert not positive(-bound,ends),'Reversed proof accepted'
                    false_face=True;seen.add(path);return
                axis=(2,1,0)[len(path)%3];pairs={k:packed_halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
                for bit in (0,1):
                    box=list(ends);box[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
                    visit(path+str(bit),{k:v[bit] for k,v in pairs.items()},box)
            visit('',initial,[(0,1,2),(0,1,1),(0,1,1)]);assert seen==paths
            counts[label]=len(paths)
    assert false_face
    return {'status':'independently verified complete sparse-chart exclusion','leaves_by_case':counts,
            'Horner_substitutions_checked':list(polys),'false_missing_leaf_rejected':True,'false_reversed_proof_rejected':True,
            'scope':'All three cases in the bounded sparse chart; original-region coverage requires the sparse-bounds certificate',
            'cover_sha256':hashlib.sha256(rp.read_bytes()).hexdigest(),'chart_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-sparse-chart-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED complete sparse-chart replay and independent substitutions',flush=True)
