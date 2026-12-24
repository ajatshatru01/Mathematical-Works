"""Independent rational Bernstein replay of the symmetric singularity exclusion."""
import hashlib,json,sys
from pathlib import Path
import sympy as sp
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'solver'))
from exact_root_input import decode
from integer_bernstein_cover import coefficients,halves
from replay_affine_exact_cover import positive,accounting
from progress_log import stage,emit
import check_symmetric_family as sf

def read(rel):return json.loads((ROOT/rel).read_text())
def digest(rel):return hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()
def strip(p):
    for z in (p.gens[0],1-p.gens[0],p.gens[1],1-p.gens[1]):
        while True:
            q,r=sp.div(p,sp.Poly(z,*p.gens))
            if not r.is_zero:break
            p=q
    return p
def accepted(why,t,e):
    pos=lambda k:positive(t[k],e)
    neg=lambda k:positive(-t[k],e)
    if why=='nonzero_curvature':return pos('curvature') or neg('curvature')
    if why=='nonpositive_penalty':return t['negative_penalty'].min()>=0
    if why=='above_axis':return pos('axis_gap')
    if why=='negative_quartic':return (pos('quartic_n') and neg('quartic_d')) or (neg('quartic_n') and pos('quartic_d'))
    return why in t and pos(why)
def replay(ps,rows,pending,box,axes,ends):
    paths=accounting(rows,pending);lookup={r['path']:r['reason'] for r in rows};pending=set(pending);seen=set()
    if rows:
        try:accounting(rows[1:],pending)
        except AssertionError:pass
        else:raise AssertionError('missing leaf accepted')
    def visit(path,t,e):
        if path in pending:seen.add(path);return
        if path in lookup:
            assert accepted(lookup[path],t,e),path
            assert not accepted('invented false claim',t,e)
            seen.add(path)
            if len(seen)%500==0:emit('symmetric-independent-replay',completed=len(seen),total=len(paths))
            return
        axis=axes[len(path)%2];pairs={k:halves(v,axis) for k,v in t.items()};lo,hi,den=e[axis]
        for bit in (0,1):
            ee=list(e);ee[axis]=(2*lo,lo+hi,2*den) if bit==0 else (lo+hi,2*hi,2*den)
            visit(path+str(bit),{k:v[bit] for k,v in pairs.items()},ee)
    visit('',{k:coefficients(p,box) for k,p in ps.items()},ends);assert seen==paths
def path_box(path,box,axes):
    box=list(box)
    for depth,b in enumerate(path):
        axis=axes[depth%2];lo,hi=box[axis];mid=(lo+hi)/2
        box[axis]=(lo,mid) if b=='0' else (mid,hi)
    return box
def run():
    quartic='experiments/output/symmetric-quartic-homogeneous-v1.json'
    audit=read('certificates/symmetric-quartic-audit-v1.json');assert audit['input_sha256']==digest(quartic)
    data=read(quartic);old=read('experiments/output/symmetric-physical-curvature-v1.json')
    cover=read('experiments/output/symmetric-singular-cover-v1.json');cones=read('experiments/output/symmetric-sparse-endpoint-v1.json')
    last=read('certificates/symmetric-last-corner-v1.json')
    assert cover['quartic_sha256']==digest(quartic)==cones['quartic_sha256']
    assert cover['axis_maps_sha256']==digest('experiments/output/symmetric-physical-curvature-v1.json')
    assert last['input_sha256']==digest('experiments/output/symmetric-sparse-endpoint-v1.json')
    maps={k:tuple(map(decode,v)) for k,v in data['maps'].items()}
    ps={'curvature':maps['curvature'][0],'quartic_n':maps['quartic'][0],'quartic_d':maps['quartic'][1]}
    S,H=ps['curvature'].gens
    with stage('symmetric-axis-and-penalty-independent-identities'):
        for name,expr in [('negative_penalty',-sf.lam),('axis_gap',sf.V-sf.v)]:
            n,d=map(decode,old['maps'][name]);assert sp.cancel(n.as_expr()/d.as_expr()-expr)==0
            record=old['covers']['den_'+name];assert not record['unresolved']
            replay({name:d},record['leaves'],[],[(sp.S(0),sp.S(1))]*2,(0,1),[(0,1,1)]*2);ps[name]=n
    ps={k:strip(p) for k,p in ps.items()}
    for k,p in ps.items():assert p.as_expr()==decode(cover['polynomials'][k]).as_expr()
    with stage('symmetric-full-square-independent-cover'):
        replay(ps,cover['excluded'],cover['unresolved'],[(sp.S(0),sp.S(1))]*2,(0,1),[(0,1,1)]*2)
        for path in cover['unresolved']:
            sb,hb=path_box(path,[(sp.S(0),sp.S(1))]*2,(0,1))
            assert 1-sb[0]<=sp.Rational(1,128) and hb[1]<=sp.Rational(1,128)
    u,v=sp.symbols('u v');cone_box=[(sp.S(0),sp.Rational(1,128)),(sp.S(0),sp.S(1))]
    for row in cones['records']:
        pivot=row['pivot'];cp={}
        with stage('symmetric-cone-independent-replay',pivot=pivot):
            for k,p in ps.items():
                item=row['polynomials'][k];q=decode(item['polynomial']);powers=item['removed_positive_powers']
                substitution={S:1-u,H:u*v} if pivot==0 else {S:1-u*v,H:u}
                actual=sp.Poly(p.as_expr().subs(substitution,simultaneous=True),u,v)
                assert actual.as_expr()==sp.Poly(q.as_expr()*u**powers[0]*v**powers[1],u,v).as_expr();cp[k]=q
            replay(cp,row['excluded'],row['unresolved'],cone_box,(1,0),[(0,1,2)]*2)
            if pivot==1:assert not row['unresolved'];continue
            box=[tuple(map(sp.Rational,pair)) for pair in last['box']]
            for path in row['unresolved']:
                pb=path_box(path,cone_box,(1,0));assert all(a<=c<=d<=b for (a,b),(c,d) in zip(box,pb))
            C=cp['curvature'];N=cp['quartic_n']
            for step in last['steps']:
                Q=decode(step['curvature_multiplier']);new=decode(step['result'])
                assert sp.expand(N.as_expr()-Q.as_expr()*C.as_expr()-u*new.as_expr())==0;N=new
            num=coefficients(N,box);den=coefficients(cp['quartic_d'],box)
            assert num.min()>0 and den.max()<0
            assert not (-num).min()>0 and not (-den).max()<0
    inputs=[quartic,'certificates/symmetric-quartic-audit-v1.json','experiments/output/symmetric-physical-curvature-v1.json','experiments/output/symmetric-singular-cover-v1.json','experiments/output/symmetric-sparse-endpoint-v1.json','certificates/symmetric-last-corner-v1.json']
    return {'status':'verified equal-magnitude non-axis singular-global-winner exclusion','square_excluded':len(cover['excluded']),'square_endpoint_boxes':len(cover['unresolved']),'cone_excluded':sum(len(r['excluded']) for r in cones['records']),'last_corner_boxes':last['coverage_count'],'missing_leaf_and_false_sign_rejected':True,'scope':'0<S<1, I>0, lambda>0, equal weight magnitudes only; unequal-magnitude common and mixed remain open','inputs_sha256':{p:digest(p) for p in inputs},'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if __name__=='__main__':
    out=ROOT/'certificates/symmetric-singularity-exclusion-v1.json'
    if out.exists():raise RuntimeError('Fresh report required')
    out.write_text(json.dumps(run(),indent=2)+'\n');print('VERIFIED equal-magnitude singularity exclusion',flush=True)
