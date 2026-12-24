"""Closed upper S face. Rational simultaneous separator for the mixed-weak chart."""
from audit_interior_radial import normalized,global_tests
from ordinary_tensor import *
from fractions import Fraction as F
from replay_affine_exact_cover import accounting,positive
from integer_bernstein_cover import halves
def sep(a,b):
    # Solve a_i + c b_i > 0 for a single rational c. Floating point proposes only.
    ar=a.astype(float);br=b.astype(float)
    mask=br>0;rev=br<0
    if ((br==0)&(ar<=0)).any() or not mask.any() or not rev.any():return None
    lo=(-ar[mask]/br[mask]).max();hi=(-ar[rev]/br[rev]).min()
    if not lo<hi:return None
    v=F(float((lo+hi)/2)).limit_denominator(10**16)
    if (a*v.denominator+b*v.numerator).min()>0:return str(v)
def setup(upper):
    ps=global_tests(normalized('strong'),normalized('mixed'))
    selected={'E':ps['E'],'gap1':ps['gap1'],'penalty':-ps['penalty'],'P':-ps['P'],'gap2':ps['gap2'],'R':-ps['R']}
    deg=tuple(map(max,zip(*(p.degree_list() for p in selected.values()))))
    box=[(F(7,16),upper)]+[(0,1)]*3
    return {k:coefficients(p,box,degrees=deg) for k,p in selected.items()}
def run(upper,limit,out):
    with stage('physical-inequalities',upper=str(upper)):tables=setup(upper)
    stack=[('',tables,[(1,2,3)]+[(0,1,1)]*3)]
    rows={};pending=[];n=0;last=monotonic()
    def save():
        counts=Counter(x[0] for x in rows.values())
        emit('joint-progress',visited=n,certified=len(rows),counts=dict(counts),retained=len(pending),queued=len(stack))
        tmp=out.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(upper=str(upper),rows=rows,pending=pending+[p for p,_,_ in stack],counts=counts,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,out)
    with stage('mixed-joint-separation'):
        while stack:
            path,t,e=stack.pop();n+=1;why=None
            if positive(t['E'],e) or positive(-t['E'],e):why=('E',)
            else:
                for key,z in t.items():
                    if key=='E':continue
                    if positive(z,e) or (key in ('P','R','penalty') and z.min()>=0):why=(key,'0');break
                    u=sep(z,t['E'])
                    if u is not None:why=(key,u);break
            if why:rows[path]=why
            elif len(path)>=24:pending.append(path)
            else:
                axis=(1,2,3,0)[len(path)%4];a,b,c=e[axis]
                pairs={k:halves(v,axis) for k,v in t.items()}
                for bit in (1,0):
                    box=list(e);box[axis]=(a+b,2*b,2*c) if bit else (2*a,a+b,2*c)
                    stack.append((path+str(bit),{k:v[bit] for k,v in pairs.items()},box))
            if n%250==0 or monotonic()-last>10:save();last=monotonic()
            if n>=limit:break
    accounting([dict(path=p) for p in rows],pending+[p for p,_,_ in stack]);save()
    print('visited',n,'covered',len(rows),'open',len(pending)+len(stack),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT_OUT/f'mixed-joint-{sys.argv[1]}.json';assert not out.exists()
    run(F(sys.argv[1].replace('_','/')),int(sys.argv[2]),out)
