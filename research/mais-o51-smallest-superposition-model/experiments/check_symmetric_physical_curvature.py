"""Exact antisymmetric curvature exclusion on the competitive symmetric family."""
import json,hashlib,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'solver'),str(ROOT/'algebraic')]
import check_symmetric_family as sf
from unified_loss import chamber_loss
from exact_root_input import encode
from integer_bernstein_cover import coefficients,packed,packed_halves
from replay_affine_exact_cover import positive
from progress_log import stage,emit

def cover(polys,nonnegative=()):
    initial={k:packed(coefficients(p,[(0,1)]*2)) for k,p in polys.items()}
    stack=[('',initial,[(0,1,1)]*2)];leaves=[];pending=[];visited=0
    while stack:
        path,t,ends=stack.pop();visited+=1;reason=None
        for k,(lo,hi) in t.items():
            if positive(lo,ends) or (k in nonnegative and lo.min()>=0):reason=k;break
        if reason:leaves.append({'path':path,'reason':reason})
        elif len(path)>=24 or visited>=20000:
            pending.append(path)
            if visited>=20000:pending.extend(p for p,_,_ in stack);stack.clear()
        else:
            axis=len(path)%2;pairs={k:packed_halves(v,axis) for k,v in t.items()};lo,hi,den=ends[axis]
            for bit in (1,0):
                box=list(ends);box[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
                stack.append((path+str(bit),{k:v[bit] for k,v in pairs.items()},box))
        if visited%200==0:emit('symmetric-curvature-progress',visited=visited,excluded=len(leaves),unresolved=len(pending))
    return {'leaves':leaves,'unresolved':pending,'visited':visited}

def run():
    S,H=sf.s,sf.h;a,t,b=sp.symbols('alpha interference bias');r=sf.r
    with stage('physical-antisymmetric-Schur-curvature'):
        F=chamber_loss(S,a,-t,b,'++-+');at={a:r,t:r,b:r*H}
        Fa,Faa,Fab,Fbb=[sp.cancel(z.subs(at,simultaneous=True)) for z in (sp.diff(F,a),sp.diff(F,a,2),sp.diff(F,a,b),sp.diff(F,b,2))]
        K=sp.cancel(r*Fa*Fbb+r*r*(Faa*Fbb-Fab*Fab))
        maps={}
        for name,expr in [('curvature',K),('negative_penalty',-sf.lam),('axis_gap',sf.V-sf.v)]:
            n,den=sp.fraction(sp.cancel(expr))
            if den.subs({S:sp.Rational(1,2),H:sp.Rational(1,2)})<0:n,den=-n,-den
            maps[name]=[sp.Poly(n,S,H),sp.Poly(den,S,H)]
            print('MAP',name,[p.degree_list() for p in maps[name]],flush=True)
    records={}
    for name,(n,den) in maps.items():
        with stage('symmetric-positive-denominator',polynomial=name):records['den_'+name]=cover({name:den})
    with stage('competitive-symmetric-curvature-cover'):
        records['competitive']=cover({k:v[0] for k,v in maps.items()},nonnegative=('negative_penalty',))
    return {'status':'complete competitive symmetric curvature certificate' if all(not r['unresolved'] for r in records.values()) else 'partial symmetric curvature cover',
            'maps':{k:[encode(p) for p in v] for k,v in maps.items()},'covers':records,
            'formula':'eta curvature after independent bias elimination equals 2*K/Fbb, at a=c=t=r and equal optimal biases; Fbb>0 by scalar bias theorem',
            'scope':'Antisymmetric mode only. Symmetric mode positivity uses the established restricted-family penalty monotonicity and strict bias curvature.',
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}

if __name__=='__main__':
    out=ROOT/'experiments/output/symmetric-physical-curvature-v1.json'
    if out.exists():raise RuntimeError('Fresh output required')
    result=run();out.write_text(json.dumps(result,indent=2)+'\n');print(result['status'],flush=True)
