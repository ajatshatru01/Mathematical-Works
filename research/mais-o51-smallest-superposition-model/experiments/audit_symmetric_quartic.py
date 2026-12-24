"""Independent formal-jet audit of the physical reduced fourth derivative."""
import json,sys,hashlib
from pathlib import Path
import sympy as sp
from sympy.polys.fields import field
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
import check_symmetric_family as sf
from check_intermediate_disappearance import chamber_moment
from exact_root_input import decode
from progress_log import stage

def run():
    with stage('generic-implicit-bias-Taylor-audit'):
        x,y=sp.symbols('x y');der={(i,j):sp.Symbol('D%d%d'%(i,j)) for i in range(5) for j in range(5-i) if i+j>0}
        der[0,1]=sp.S.Zero
        jet=sum(a*x**i*y**j/(sp.factorial(i)*sp.factorial(j)) for (i,j),a in der.items())
        slope=-der[1,1]/der[0,2];force=der[2,1]+2*der[1,2]*slope+der[0,3]*slope**2
        accel=-force/(2*der[0,2])
        composed=sp.Poly(sp.expand(jet.subs(y,slope*x+accel*x*x)),x)
        phi3=der[3,0]+3*der[2,1]*slope+3*der[1,2]*slope**2+der[0,3]*slope**3
        phi4=sum(sp.binomial(4,j)*der[4-j,j]*slope**j for j in range(5))-3*force**2/der[0,2]
        assert sp.cancel(6*composed.nth(3)-phi3)==0
        assert sp.cancel(24*composed.nth(4)-phi4)==0
        assert sp.cancel(24*composed.nth(4)-(phi4+force**2/der[0,2]))!=0
        A,B,Q=sp.symbols('A B Q');reduced=A*x*x/2+B*x*y*y/2+Q*y**4/24
        assert sp.expand(24*reduced.subs(x,-B*y*y/(2*A))/y**4-(Q-3*B*B/A))==0
    S,H=sf.s,sf.h;X,Y=sp.symbols('X Y');rf,ss,hh=field([S,H],sp.QQ);R=rf.from_expr(sf.r);L=rf.from_expr(sf.lam)
    with stage('independent-normalized-moment-series'):
        moment=chamber_moment(S,1+X,-1,H+Y,'++-+')
        series=sp.Poly(sp.expand(sp.series(moment,X,0,6).removeO()),X,Y)
        partials={}
        for order in range(1,5):
            for j in range(order+1):
                i=order-j
                ma=rf.from_expr(series.coeff_monomial(X**i*Y**j)*sp.factorial(i)*sp.factorial(j))
                mb=rf.from_expr(series.coeff_monomial(X**(i+1)*Y**j)*sp.factorial(i+1)*sp.factorial(j))
                partials[i,j]=R**(2-order)*ma-R**(1-order)*mb
    with stage('quartic-map-reconciliation'):
        bp=-partials[1,1]/partials[0,2];v2=partials[2,0]+partials[1,1]*bp
        v3=partials[3,0]+3*partials[2,1]*bp+3*partials[1,2]*bp**2+partials[0,3]*bp**3
        force=partials[2,1]+2*partials[1,2]*bp+partials[0,3]*bp**2
        v4=sum(int(sp.binomial(4,j))*partials[4-j,j]*bp**j for j in range(5))-3*force**2/partials[0,2]
        C=2*(R*partials[1,0]+R*R*v2);fixed=2*(R*partials[1,0]+7*R*R*v2+6*R**3*v3+R**4*v4)
        radial=-4*R*L.diff(hh)/R.diff(hh);cross=C.diff(hh)/R.diff(hh);quartic=fixed-3*cross**2/radial
        values={'curvature':C,'quartic':quartic,'radial':radial,'bias_curvature':partials[0,2]}
        src=ROOT/'experiments/output/symmetric-quartic-homogeneous-v1.json';data=json.loads(src.read_text())
        for name,pair in data['maps'].items():
            n,d=map(decode,pair);stored=rf.from_expr(n.as_expr())/rf.from_expr(d.as_expr());assert stored==values[name]
        AH=rf.from_expr(sp.diff(sf.A,H));assert R.diff(hh)+R*partials[0,2]/AH==0
    with stage('restricted-symmetric-family-monotonicity-replay'):sf.verify()
    return {'status':'independently verified physical reduced quartic maps',
            'generic_implicit_bias_jet_checked':True,'scale_elimination_jet_checked':True,'false_quartic_coefficient_rejected':True,
            'independent_moment_series_checked':True,'restricted_family_monotonicity_replayed':True,
            'scope':'At zero antisymmetric curvature, a negative reported quartic excludes a local minimum. Does not itself certify the covering regions.',
            'input_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'certificates/symmetric-quartic-audit-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED independent symmetric fourth-order audit',flush=True)
