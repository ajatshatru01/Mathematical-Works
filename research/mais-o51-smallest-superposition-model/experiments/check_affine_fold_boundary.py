"""Exact boundary restrictions for choosing the next affine exclusion chart."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json'
    data=json.loads(source.read_text());factors=[decode(r['polynomial']) for r in data['fold_factors']]
    F=max(factors,key=lambda p:p.total_degree());q,d,h=F.gens;records=[]
    for var,end in ((q,0),(q,1),(d,0),(d,1),(h,0),(h,1)):
        with stage('fold-boundary-restriction',variable=str(var),endpoint=end):
            p=sp.Poly(F.as_expr().subs(var,end),*F.gens)
            content,factors=sp.factor_list(p)
            restored=sp.Poly(content,*F.gens)
            for factor,power in factors:restored*=factor**power
            assert restored==p and restored+sp.Poly(1,*F.gens)!=p
            rows=[{'factor':encode(f),'multiplicity':int(m)} for f,m in factors]
            records.append({'variable':str(var),'endpoint':end,'content':str(content),'factors':rows,
                            'restriction':str(sp.factor(p.as_expr()))})
            print(str(var),end,str(sp.factor(p.as_expr())),flush=True)
    return {'status':'verified boundary polynomial identities only',
            'scope':'Excluded parameter endpoints; zero boundary restrictions do not prove occurrence or absence in the open cube',
            'records':records,'false_additive_identity_rejected':True,
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'experiments/output/affine-fold-boundary-identities-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    out.write_text(json.dumps(run(),indent=2)+'\n')
