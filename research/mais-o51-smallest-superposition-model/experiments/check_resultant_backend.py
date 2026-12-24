"""Compare exact backends including degree loss, shared factors and real charts."""
from pathlib import Path
import sys,json,time,random
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
from exact_resultant import resultant
from progress_log import stage

def cases():
    x,y,z=sp.symbols('x y z')
    yield 'degree-loss',y*x*x+x+z,y*x+z,x
    yield 'common-factor',(x-y)*(x*x+z),(x-y)*(x+1),x
    yield 'rational',(x*x+y)/7,(x+z)/3,x
    yield 'constant',sp.Integer(2),x*x+y,x
    yield 'zero',sp.Integer(0),x*x+y,x
    rng=random.Random(610)
    for k in range(8):
        polys=[sum((rng.randint(-3,3)+rng.randint(-2,2)*y+z)*x**j for j in range(4)) for _ in range(2)]
        yield f'seed610-{k}',*polys,x
    from disappearance_selector import build,J
    _,charts=build(sp.Rational(3,5),sp.Rational(9,10),'ray')
    # Real physical boundary polynomials, keeping all other variables symbolic.
    for chart in charts[:2]:
        yield str(chart.codes),chart.boundary,sp.diff(chart.boundary,J),J

def verify():
    report=[]
    for label,a,b,x in cases():
        values={};timings={}
        for backend in ('flint','sympy'):
            started=time.perf_counter()
            with stage('backend_comparison',case=label,backend=backend):
                values[backend]=resultant(a,b,x,backend)
            timings[backend]=time.perf_counter()-started
        assert sp.Poly(values['flint']-values['sympy'],*sorted(a.free_symbols|b.free_symbols,key=str)).is_zero,label
        # A deliberately altered resultant must fail exact equality.
        assert sp.expand(values['flint']+1-values['sympy'])!=0
        report.append({'case':label,'seconds':timings})
        print(json.dumps(report[-1]),flush=True)
    print(json.dumps({'status':'passed','cases':len(report),'seed':610}),flush=True)

if __name__=='__main__':
    verify()
