"""Independent identity replay and sign audit for the axis saturations."""
import hashlib,json,sys,copy
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from replay_affine_singular_cover import expected

def step_check(g,F,step):
    multiplier=decode(step['multiplier']);Q=decode(step['fold_multiplier']);result=decode(step['result'])
    content=sp.Rational(step['content']);assert content>0
    d=F.gens[1]
    assert multiplier*g-Q*F==sp.Poly(d,*F.gens)*content*result
    return result,multiplier

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';mp=json.loads(source.read_text());ps=expected(mp)
    F=ps['fold'];q,d,h=F.gens;A=sp.Poly(decode(mp['rational_maps']['importance'][0]).as_expr().subs(d,0)/6,q,d,h)
    B,r=sp.div(sp.Poly(F.as_expr().subs(d,0),q,d,h),A);assert r.is_zero
    counts={};hashes={};false_checked=False
    for filename in ('affine-axis-saturation-v1.json','affine-axis-gap-saturation-v2.json'):
        path=ROOT/'experiments/output'/filename;data=json.loads(path.read_text());hashes[filename]=hashlib.sha256(path.read_bytes()).hexdigest()
        assert data['input_sha256']==hashlib.sha256(source.read_bytes()).hexdigest()
        for row in data['records']:
            g=ps[row['case']];power=0
            for step in row['steps']:
                if not false_checked:
                    wrong=copy.deepcopy(step);wrong['result']=encode(decode(step['result'])+sp.Poly(1,*F.gens))
                    try:step_check(g,F,wrong)
                    except AssertionError:pass
                    else:raise AssertionError('False saturation accepted')
                    false_checked=True
                g,multiplier=step_check(g,F,step)
                assert multiplier.as_expr()==B.as_expr() or multiplier.as_expr()==1
                if multiplier.as_expr()==B.as_expr():power+=1
            assert g.as_expr()==decode(row['final']).as_expr()
            if 'necessary_nonpositive' in row:
                assert row['B_power']==power
                signed=g if power%2==0 else B*g
                assert decode(row['necessary_nonpositive'])==signed and signed!=-signed
            counts[row['case']]=len(row['steps'])
    assert false_checked
    return {'status':'verified necessary equations and sign-preserving comparisons for d>0',
            'steps_by_case':counts,'false_saturation_rejected':True,'comparison_signs_checked':True,
            'scope':'Algebraic implications only; does not itself exclude all near-axis boxes',
            'input_sha256':hashes,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/affine-axis-saturation-replay-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED axis saturation identities and inequality signs',flush=True)
