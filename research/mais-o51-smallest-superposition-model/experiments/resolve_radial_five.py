from radial_remaining import *
from fractions import Fraction as F
from integer_bernstein_cover import halves
from replay_affine_exact_cover import positive,accounting
def select(p):
    return [(int(p[i::4],2),int(p[i::4],2)+1,2**len(p[i::4])) for i in (1,0,2,3)]
def main():
    src=ROOT/'experiments/output/radial-rem-common.json'
    paths=[p for p,x in json.loads(src.read_text())['results'].items() if x in ('positive-angular','rank-zero-possible')]
    assert len(paths)==5
    data=json.loads((ROOT/'experiments/output/schur-common-v1.json').read_text())
    ps={name:sp.Poly.from_dict({tuple(e):v for e,v in data[name]},(s,d,h,k)) for name in ['E','penalty','gap1','gap2','P','R']}
    fs={tag:setup(tag) for tag in ('strong','common')}
    answers={};pending=[]
    for p in paths:
        with stage('radial-remaining',path=p):
            ends=select(p);box=[(F(i,n),F(j,n)) for i,j,n in ends]
            t={name:coefficients(poly,box) for name,poly in ps.items()}
            stack=[(p,t,ends)];n=0
            while stack:
                path,t,ends=stack.pop();n+=1
                if positive(t['E'],ends) or positive(-t['E'],ends):why='bias'
                elif any(t[k].max()<=0 for k in ('penalty','P','R')):why='poly:'+next(k for k in ('penalty','P','R') if t[k].max()<=0)
                elif positive(t['gap1'],ends) or positive(t['gap2'],ends):why='poly:gap1' if positive(t['gap1'],ends) else 'poly:gap2'
                else:why=radial_case(path,'common',fs)
                if why not in ('positive-angular','rank-zero-possible'):answers[path]=why
                elif len(path)>=36 or n>4000:pending.append(path)
                else:
                    axis=(1,0,2,3)[len(path)%4];i,j,den=ends[axis];pairs={k:halves(v,axis) for k,v in t.items()}
                    for bit in (0,1):
                        e=list(ends);e[axis]=(i+j,2*j,2*den) if bit else (2*i,i+j,2*den)
                        stack.append((path+str(bit),{k:v[bit] for k,v in pairs.items()},e))
                if n%100==0:emit('last-box',visited=n,pending=len(pending))
            print(p,n,Counter(answers.values()),len(pending),flush=True)
    return dict(answers=answers,pending=pending)
if __name__=='__main__':
    out=ROOT/'experiments/output/radial-last-five-v3.json';assert not out.exists()
    out.write_text(json.dumps(main()))
