"""Exact candidate degeneracies of importance along the axis-limit fold."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode,encode
from progress_log import stage

def run():
    source=ROOT/'experiments/output/affine-reduced-singularity-map-v1.json';data=json.loads(source.read_text())
    F=max((decode(r['polynomial']) for r in data['fold_factors']),key=lambda p:p.total_degree())
    P,C=map(decode,data['rational_maps']['importance']);q,d,h=F.gens
    A=sp.Poly(P.as_expr().subs(d,0)/6,h,domain=sp.QQ.frac_field(q))
    rem=lambda e:sp.rem(sp.Poly(e,h,domain=sp.QQ.frac_field(q)),A).as_expr()
    def at(poly,*variables):
        for v in variables:poly=poly.diff(v)
        return rem(poly.as_expr().subs(d,0))
    with stage('axis-fold-taylor-derivatives'):
        a=at(F,h);b=-at(F,d)
        aa=rem(a*a);bb=rem(b*b);ab=rem(a*b)
        c=-rem(at(F,d,d)*aa+2*at(F,d,h)*ab+at(F,h,h)*bb)
        p2=rem(at(P,d,d)*rem(aa*a)+2*at(P,d,h)*rem(b*aa)+at(P,h,h)*rem(bb*a)+at(P,h)*c)
        p1=rem(at(P,d)*a+at(P,h)*b)
        c1=at(C,d);c2=rem(at(C,d,d)*a+2*at(C,d,h)*b)
        numerator=sp.cancel(rem(p2*c1-rem(p1*c2)*a))
        num,den=sp.fraction(numerator);num=sp.Poly(num,q,h);den=sp.Poly(den,q,h)
        print('TANGENT_NUM',num.degree_list(),len(num.terms()),flush=True)
    with stage('axis-tangent-resultant'):
        resultant=sp.factor(sp.resultant(A.as_expr(),num.as_expr(),h))
        rn,rd=sp.fraction(resultant)
        roots=sp.Poly(rn,q).intervals(eps=sp.Rational(1,10**12))
        interior=[(pair,m) for pair,m in roots if pair[1]>0 and pair[0]<1 and pair not in ((sp.S.Zero,sp.S.Zero),(sp.S.One,sp.S.One))]
        print('RESULTANT',resultant,'INTERIOR',interior,flush=True)
    return {'status':'exact axis-fold tangent construction; candidate boundary degeneracies only',
            'formula':'dw_fold/dd at d=0 equals numerator / (denominator * 2*F_h^3*C_d^2), on A=0',
            'numerator':encode(num),'denominator':encode(den),'resultant':str(resultant),
            'interior_resultant_roots':[[str(a),str(b),int(m)] for (a,b),m in interior],
            'scope':'Requires physical-root filtering and independent Taylor replay before a nondegeneracy claim; no finite-d or global exclusion',
            'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'experiments/output/affine-axis-fold-tangent-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    out.write_text(json.dumps(run(),indent=2)+'\n')
