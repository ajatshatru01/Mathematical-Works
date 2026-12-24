"""Join previously replayed strips and corner proofs. Keep every uncovered path."""
from audit_upper_partition import verify, ROOT, ROOT_OUT, stage, emit
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from hashlib import sha256
import json
def digest(p):return sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def src(name):return digest(Path(__file__).with_name(name+'.py'))
def negative(f):
    try:f()
    except AssertionError:return
    raise AssertionError("negative control accepted")
def reason(p,tag):
    assert len(p)==20 and set(p)<={'0','1'}
    i,j,h,k=[int(p[o::4],2) for o in range(4)]
    common=tag=='common'
    if i<(2 if common else 1) and j>=(30 if common else 31):return 'corner'
    S=F(j,32);q=1-S;d=F(i,32);D=d+F(1,32)
    if D<=(4*(q-F(1,32))/(8+q-F(1,32)) if common else (q-F(1,32))/(2-q+F(1,32))):return 'ratio'
    # a>=1-1/sqrt(2)>29/100. A stronger bound follows from both axis tests.
    A=F(29,100);C=D*D/S
    if C<1:
        for n in range(30,101):
            if (1-F(n,100))**2*(1-C)**2>=2*C: A=F(n,100)
    cap=q/(2*S*S)
    if A*d*(1-F(h+1,32))>cap:return 'strong'
    low=1-D*F(k+1,32) if common else (1-D)*F(k,32)
    if A*d*low>cap:return 'weak'
    if not common and D*(1-d)*F(k+1,32)/S<(q-F(1,32))*(1-C)/2:return 'deficiency'
    return 'pending'
def check(t,name):
    cert=ROOT/'certificates'
    hashes={}
    def report(s):
        p=cert/(s+'.json');hashes[s]=digest(p);return read(p)
    common=t=='common'
    endpoint=F(report('ordinary-band-joins-v3')['bands'][t]['through'])
    for n in (['c1011','c1114'] if common else ['m26r']):
        a=report(t+'-band-'+n+'-v1')
        assert a['source']==src('audit_intermediate_band')
        assert a['input_hash']==digest(ROOT_OUT/(('intermediate-' if common else 'mixed-band-proof-')+n+'.json'))
        assert a['review']==read(ROOT_OUT/f'validated-{n}.json') and a['review']['finished']
        assert F(a['lower'])==endpoint<F(a['upper'])
        endpoint=F(a['upper'])
    u=report('upper-partition-'+name+'-v1')
    def join(x):assert x==F(u['lo'],32) and u['tag']==t and u['hi']==32
    join(endpoint);negative(lambda:join(endpoint+F(1,32)))
    paths=[ROOT_OUT/f'upper-{infix}{name}.json' for infix in ('','det-')]
    assert u['inputs']==list(map(digest,paths)) and u['source']==src('audit_upper_partition') and u['missing_and_opposite_rejected']
    data,det=map(read,paths);verify(data,det)
    assert data['lo']==u['lo'] and len(det['pending'])==u['open']
    negative(lambda:verify(data,dict(det,pending=det['pending'][1:])))
    if common:
        c=report('common-corner-16-v1')
        assert c['size']==16 and not c['open'] and c['reversed_cubic_rejected']
        assert c['source']==src('audit_common_corner_profile') and c['generator']==src('common_corner_profile')
    else:
        c=report('mixed-corner-32-v1')
        assert c['missing_and_wrong_sign_rejected'] and [v['large'] for v in c['replays']]==[False,True]
        for k,v in c['sources'].items():assert src(k)==v
        for i,v in enumerate(c['replays']):assert v['input']==digest(ROOT_OUT/f'mixed-corner-{i}e.json')
    r={p:reason(p,t) for p in det['pending']}
    def validate(rows):
        assert sorted(rows)==sorted(det['pending'])
        assert all(reason(p,t)==key for p,key in rows.items())
    validate(r)
    todo=sorted(p for p,z in r.items() if z=='pending')
    negative(lambda:validate({**r,todo[0]:'corner'}))
    return dict(through=str(endpoint),inputs=hashes,counts=Counter(r.values()),pending=todo,by_s=Counter(int(p[1::4],2) for p in todo))
def run():
    out={'source':digest(Path(__file__)),'status':'partial','negative_controls':['endpoint','omission','false corner']}
    for tag,key in (('common','uc14'),('mixed','um27')):
        with stage('join',chart=tag):
            out[tag]=check(tag,key)
            emit('joined',chart=tag,counts=dict(out[tag]['counts']))
            print(tag,out[tag]['counts'],out[tag]['by_s'],flush=True)
    return out
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    p=ROOT/'certificates/intermediate-frontier-v1.json'
    result=run()
    if p.exists():assert read(p)==json.loads(json.dumps(result))
    else:p.write_text(json.dumps(result,indent=2))
