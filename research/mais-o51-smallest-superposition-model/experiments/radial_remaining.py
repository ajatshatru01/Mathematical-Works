"""Check radial coefficient at every low-sparsity leaf. Keep all undecided paths."""
from scalar_schur_refine import *
from collections import Counter
def radial_case(p,tag,fs):
    if int(p[1::4],2)*16>=7*2**len(p[1::4]):return 'high-S'
    P,a,b,c=fs['strong'](project(p,2));R,x,y,z=fs[tag](project(p,3))
    if P<0 or R<0:return 'signal'
    A=a*R+x*P;B=b*R+y*P;C=c*R+z*P
    if C>0:return 'positive-radial'
    if C<0 or A<0:return 'negative'
    if not B.contains(0):return 'nonzero-cross'
    if A>0:return 'positive-angular'
    return 'rank-zero-possible'
def solve(tag,fs):
    path=ROOT/f'experiments/output/refined-schur-{tag}-20.json'
    data=json.loads(path.read_text());results={}
    for i,p in enumerate(data['results']):
        results[p]=radial_case(p,tag,fs)
        if i%2000==0:emit('radial-audit',completed=i,total=len(data['results']),chart=tag)
    print(tag,Counter(results.values()),flush=True)
    return dict(results=results,parent=hashlib.sha256(path.read_bytes()).hexdigest())
if __name__=='__main__':
    with stage('radial-remaining'):
        fs={'strong':setup('strong')}
        for tag in ['mixed','common']:
            fs[tag]=setup(tag);out=ROOT/f'experiments/output/radial-rem-{tag}.json';assert not out.exists()
            out.write_text(json.dumps(solve(tag,fs)))
