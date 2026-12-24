"""Stronger quadratic Hessian margins and faster exact polynomial evaluation.

Preserves the first rectangle checker and its replay hashes unchanged.
The revised bound retains the favorable quadratic term instead of treating
every quadratic coefficient as an adverse linear perturbation.
"""
import argparse,json,hashlib,platform
from pathlib import Path
import sympy as sp
from parameter_bernstein_margin import RadiusAudit,controls
import check_unequal_parameter_rectangle as base
from progress_log import stage
Q=sp.Rational

class QuadraticRadiusAudit(RadiusAudit):
    def anchor(self,p):
        # Poly.eval performs exact substitution without expanding an Expr.
        result=p.eval(self.center)
        return sp.Poly(result,*self.shape)

    def positive_matrix(self,matrix,box,label):
        entries={}
        for i in range(3):
            for j in range(i,3):
                low,high,L=self.interval(matrix[i][j],box)
                entries[i,j]=(low if i==j else max(abs(low),abs(high)),L)
        for i in range(3):
            a,L=entries[i,i]
            self.positive(a,L,f'{label}:diagonal-{i}')
        for i in range(3):
            for j in range(i+1,3):
                a,La=entries[i,i];b,Lb=entries[j,j];c,Lc=entries[i,j]
                margin=a*b-4*c*c
                if margin<=0:raise ValueError(f'No anchor curvature margin: {label}')
                linear=a*Lb+b*La+8*c*Lc
                # g(e)=margin-linear*e+(La*Lb-4Lc^2)*e^2.
                # Keep La*Lb>=0. Allocate at most margin/4 to each
                # potentially adverse term, leaving margin/2 strictly.
                if linear:
                    self.restrict(margin/(4*linear),f'{label}:pair-linear-{i}-{j}',margin,linear)
                if Lc:
                    limit=Q(1)
                    while 16*Lc*Lc*limit*limit>margin:limit/=10
                    self.restrict(limit,f'{label}:pair-quadratic-{i}-{j}',margin,4*Lc*Lc)
                e=self.radius
                assert (a-e*La)*(b-e*Lb)-4*(c+e*Lc)**2>0

def fast_congruence(matrix,point,rounded=True):
    evaluated=sp.Matrix([[p.eval({**point,**base.CENTER}) for p in row] for row in matrix])
    low,_=evaluated.LDLdecomposition(hermitian=False);W=low.inv()
    if rounded:W=W.applyfunc(lambda z:Q(round(float(z)*10000),10000))
    assert W.det()!=0
    return [[sum((matrix[k][l]*(W[i,k]*W[j,l]) for k in range(3) for l in range(3)),base.poly(0))
             for j in range(3)] for i in range(3)]

def matrix_controls():
    x,S,I=sp.symbols('x S I');gens=(x,S,I)
    p=lambda z:sp.Poly(z,*gens)
    audit=QuadraticRadiusAudit((x,),(S,I),(Q(3,5),Q(9,10)))
    matrix=[[p(1) if i==j else p(1000*(S-Q(3,5))) for j in range(3)] for i in range(3)]
    audit.positive_matrix(matrix,[(Q(0),Q(1))],'control')
    assert 0<audit.radius<=Q(1,4000)
    assert 1-4*(1000*Q(1,1000))**2<0  # false oversized pair margin
    try:audit.positive_matrix([[p(-1) if i==j else p(0) for j in range(3)] for i in range(3)],[(Q(0),Q(1))],'false')
    except ValueError:pass
    else:raise AssertionError('Accepted negative-definite matrix')
    print('Quadratic margin controls passed',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Certificate assertions require Python without -O')
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    if args.report.exists():parser.error('Use a fresh report path')
    with stage('expanded-parameter-rectangle'):
        controls();matrix_controls()
        audit=QuadraticRadiusAudit((*base.VARS,base.ell),base.PARAMS,(Q(3,5),Q(9,10)),shape_radii=(1,1,1,Q(27,1000)))
        # Only exact evaluation changes; every resulting congruence and
        # positivity condition is independently checked by the same cover.
        base.congruence=fast_congruence
        with stage('expanded-uniform-threshold'):base.threshold(audit)
        path=base.ROOT/'certificates'/'unequal-three-fifths-ray.json'
        record=json.loads(path.read_text())
        assert record['S']=='3/5' and record['I']=='9/10' and len(record['panels'])==27
        assert Q(record['panels'][0]['penalty'][0])==0
        assert Q(record['panels'][-1]['penalty'][1])==Q(27,1000)
        assert all(Q(a['penalty'][1])==Q(b['penalty'][0]) for a,b in zip(record['panels'],record['panels'][1:]))
        for index,panel in enumerate(record['panels']):
            with stage('expanded-uniform-panel',index=index,total=27):base.panel(audit,panel,index)
        radius=audit.decimal_radius()
        files=[Path(__file__),Path(base.__file__),Path(__file__).with_name('parameter_bernstein_margin.py'),
               Path(__file__).with_name('integer_bernstein_cover.py'),Path(__file__).with_name('check_intermediate_disappearance.py'),
               Path(__file__).with_name('check_unequal_jump_rectangle.py'),Path(__file__).with_name('check_unequal_three_fifths_threshold.py'),path]
        from importlib.metadata import version
        result={'status':'verified','scope':'threshold and full ray rectangle','panels':27,'radius':str(radius),
                'rectangle':{str(x):[str(c-radius),str(c+radius)] for x,c in base.CENTER.items()},
                'restrictions':audit.restrictions,'exclusion_leaves':audit.leaves,
                'python':platform.python_version(),'versions':{x:version(x) for x in ('sympy','numpy')},
                'source_hashes':{p.relative_to(base.ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('Expanded rectangle radius',radius,flush=True)
