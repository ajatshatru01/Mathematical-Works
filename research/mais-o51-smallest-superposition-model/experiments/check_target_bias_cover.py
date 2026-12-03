"""Replay full target coverage without importing any search/generator module."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,subprocess,copy,time
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
import target_replay_kernel as k
from check_target_cover import check as check_scalar

def pending(node,box):
    if 'leaf' in node:
        return [box] if node['leaf']=='pending' else []
    i=2*node['axis']; mid=Q(node['cut']); l,r=list(box),list(box);l[i+1]=mid;r[i]=mid
    return pending(node['left'],tuple(l))+pending(node['right'],tuple(r))

def scalar_min(lo,hi):
    if lo<=1<=hi:return Q(0)
    if hi<1:return Q(5,48)*(1-hi)**2
    return (lo-1)**2/(6*(lo+1)**2)

def replay(cert,scalar):
    flint.ctx.dps=60
    check_scalar(scalar)
    if cert['schema']!='target-bias-cover-v1' or cert['local_box']!=[list(e) for e in k.LOCAL]:
        raise ValueError('Wrong schema/local region')
    if not k.local_box_valid():raise ValueError('Local convexity failed')
    expected=set(pending(scalar['tree'],tuple(map(Q,scalar['root']))))
    received=[tuple(map(Q,entry['box'])) for entry in cert['trees']]
    if len(received)!=len(set(received)) or set(received)!=expected:
        raise ValueError('Incomplete or duplicate pending-box coverage')
    counts={}
    def visit(node,box,sign,depth):
        if depth>30:raise ValueError('Excessive depth')
        if 'leaf' not in node:
            if set(node)!={'axis','cut','left','right'} or node['axis'] not in (0,1):
                raise ValueError('Invalid split')
            i=2*node['axis']; mid=Q(node['cut'])
            if not box[i]<mid<box[i+1]:raise ValueError('Invalid cut')
            l,r=list(box),list(box);l[i+1]=mid;r[i]=mid
            visit(node['left'],tuple(l),sign,depth+1);visit(node['right'],tuple(r),sign,depth+1)
            return
        why=node['leaf'];t0,t1,a0,a1=box
        if why=='outside_orientation':
            if not a1<t0:raise ValueError('Invalid orientation exclusion')
        elif why=='scalar':
            lb=scalar_min(a0,a1)+scalar_min(t0*t0/a1,t1*t1/a0)+t0*t0/50
            if not lb>Q(91,1000) or Q(node['lower'])!=lb:raise ValueError('Invalid scalar exclusion')
        elif why in ('loss','gradient','local'):
            actual=k.reason(box,sign,node['brackets'])
            if actual is None:raise ValueError(f'Unproved {why} leaf')
            # Higher replay precision can strengthen a gradient leaf to a loss leaf.
            if why=='local' and actual!='local':raise ValueError('Local containment failed')
        elif why=='positive_bias_cover':
            if sign!=1 or node['coordinate'] not in (0,1):raise ValueError('Invalid bias-cover coordinate')
            ab=(a0,a1) if node['coordinate']==0 else (t0*t0/a1,t1*t1/a0)
            def visit_bias(n,lo,hi,d):
                if d>20:raise ValueError('Excessive bias depth')
                if 'leaf' in n:
                    actual=k.positive_bias_leaf(ab,(t0,t1),(lo,hi))
                    if actual is None:raise ValueError('Unproved bias exclusion')
                    return
                if set(n)!={'cut','left','right'}:raise ValueError('Missing bias interval')
                cut=Q(n['cut'])
                if not lo<cut<hi:raise ValueError('Invalid bias cut')
                visit_bias(n['left'],lo,cut,d+1);visit_bias(n['right'],cut,hi,d+1)
            visit_bias(node['tree'],-ab[1],Q(1,4),0)
        else:raise ValueError('Unresolved or unknown leaf')
        counts[why]=counts.get(why,0)+1
    for i,entry in enumerate(cert['trees']):
        box=tuple(map(Q,entry['box']))
        visit(entry['positive'],box,1,0);visit(entry['negative'],box,-1,0)
        if i%200==0:print('Replay',i,'/',len(cert['trees']),flush=True)
    return counts

def verify_algebraic_candidate():
    # These replay actual algebra, not a status flag in the JSON.
    for script in ('check_symmetric_certificate.py','certify_target_local_minimum.py',
                   'verify_target_search_window.py','certify_positive_bias_structure.py'):
        args=[sys.executable,str(ROOT/'experiments'/script)]
        if script=='certify_target_local_minimum.py':args.append('--check-only')
        subprocess.run(args,check=True)
    import sympy as sp
    from rational_interval import rational
    winner=json.loads((ROOT/'certificates'/'symmetric-half-1-001.json').read_text())['winner']
    r=sp.Symbol('r'); rbox=tuple(map(sp.Rational,winner['r_interval']))
    b=rational(sp.sympify(winner['bias_rational_function'],locals={'r':r}),r,rbox)
    for bounds,inner in zip(k.LOCAL,(rbox,rbox,b,b)):
        if not sp.Rational(bounds[0])<inner[0]<=inner[1]<sp.Rational(bounds[1]):
            raise ValueError('Candidate not inside convex region')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization: dependent exact checkers use assertions')
    started=time.monotonic()
    cert=json.loads((ROOT/'certificates'/'target-bias-cover.json').read_text())
    scalar=json.loads((ROOT/'certificates'/'target-scalar-cover.json').read_text())
    counts=replay(cert,scalar)
    verify_algebraic_candidate()
    try:
        invalid=k.reason(tuple(map(Q,('77993/100000','77995/100000','77993/100000','77995/100000'))),
                         -1,[['0','0'],['0','0']])
    except ValueError:
        invalid=None
    if invalid is not None:raise AssertionError('Invalid bias bracket accepted')
    # Missing whole regions must fail before any expensive replay.
    bad=copy.deepcopy(cert);bad['trees'].pop()
    try:replay(bad,scalar)
    except ValueError:pass
    else:raise AssertionError('Missing region accepted')
    report={'status':'EXACT_COMPUTATIONAL_CERTIFICATE','global_optimality_verified':True,
            'params':['1/2','1','1/100'],'minimizer_orbits':1,'weight_configurations':2,
            'counts':counts,'elapsed_seconds':time.monotonic()-started,
            'proof':'T40, exact scalar cover, complete bias-bracket cover, strict convexity and exact algebraic stationary point'}
    # Replaying is read-only unless a report destination is explicitly requested.
    if '--output' in sys.argv:
        output=Path(sys.argv[sys.argv.index('--output')+1])
        output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))
