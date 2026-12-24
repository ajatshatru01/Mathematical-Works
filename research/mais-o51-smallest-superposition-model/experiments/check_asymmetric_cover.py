"""Replay full asymmetric-case coverage without importing the search generator."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,subprocess,copy,time
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
flint.ctx.dps=60
import asymmetric_replay_kernel as k
from verify_asymmetric_window import WINDOW,UPPER,verify as verify_window
from interval_stationary_replay import verify as verify_root

def scalar_min(lo,hi):
    if lo<=1<=hi:return Q(0)
    if hi<1:return Q(8,75)*(1-hi)**2
    return Q(4,15)*(lo-1)**2/(lo+1)**2

def replay(cert):
    flint.ctx.dps=60
    verify_window()
    if cert['schema']!='asymmetric-fifth-cover-v1' or cert['local_box']!=[list(e) for e in k.LOCAL]:
        raise ValueError('Wrong schema/local region')
    if not k.local_box_valid():raise ValueError('Local convexity failed')
    expected={WINDOW}
    if cert['root']!=list(map(str,WINDOW)) or cert['upper']!=str(UPPER):
        raise ValueError('Wrong compact domain or threshold')
    received=[tuple(map(Q,entry['box'])) for entry in cert['trees']]
    if len(received)!=len(set(received)) or set(received)!=expected:
        raise ValueError('Incomplete or duplicate pending-box coverage')
    counts={}
    def visit(node,box,sign,depth):
        if depth>64:raise ValueError('Excessive depth')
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
            lb=scalar_min(a0,a1)+scalar_min(t0*t0/a1,t1*t1/a0)+t0*t0/100
            if not lb>UPPER or Q(node['lower'])!=lb:raise ValueError('Invalid scalar exclusion')
        elif why=='linear_gradient':
            value=k.linear_gradient(k.gradient_data(box,sign,node['brackets']),node['row'])
            if not value.is_finite() or value.contains(0):raise ValueError('Unproved linear gradient exclusion')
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
            visit_bias(node['tree'],-ab[1],Q(2,5),0)
        else:raise ValueError('Unresolved or unknown leaf')
        counts[why]=counts.get(why,0)+1
    for i,entry in enumerate(cert['trees']):
        box=tuple(map(Q,entry['box']))
        visit(entry['positive'],box,1,0);visit(entry['negative'],box,-1,0)
        if i%200==0:print('Replay',i,'/',len(cert['trees']),flush=True)
    return counts

def verify_candidate():
    cert=json.loads((ROOT/'certificates/asymmetric-fifth-root-box.json').read_text())
    if cert['parameters']!={'S':'1/5','I':'1','lambda':'1/200'}:
        raise ValueError('Candidate parameters do not match the global cover')
    result=verify_root(cert)
    for local,small in zip(k.LOCAL,[cert['box'][i] for i in (1,0,2,3)]):
        if not Q(local[0])<Q(small[0])<Q(small[1])<Q(local[1]):
            raise ValueError('Certified root box is not inside the convex region')
    if not k.interval(*k.LOCAL[1])>k.interval(*k.LOCAL[0]):
        raise ValueError('Strict asymmetry needed for four distinct configurations')
    return result

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization: dependent exact checkers use assertions')
    started=time.monotonic()
    cert=json.loads((ROOT/'certificates'/'asymmetric-fifth-cover.json').read_text())
    counts=replay(cert)
    candidate=verify_candidate()
    try:
        invalid=k.reason(WINDOW,
                         -1,[['0','0'],['0','0']])
    except ValueError:
        invalid=None
    if invalid is not None:raise AssertionError('Invalid bias bracket accepted')
    # Missing whole regions must fail before any expensive replay.
    bad=copy.deepcopy(cert);bad['trees'].pop()
    try:replay(bad)
    except ValueError:pass
    else:raise AssertionError('Missing region accepted')
    report={'status':'EXACT_COMPUTATIONAL_CERTIFICATE','global_optimality_verified':True,
            'params':['1/5','1','1/200'],'minimizer_orbits':1,'weight_configurations':4,'candidate':candidate,
            'counts':counts,'elapsed_seconds':time.monotonic()-started,
            'proof':'Exact compact window, complete two-sign cover, strict convexity and independently certified stationary root'}
    # Replaying is read-only unless a report destination is explicitly requested.
    if '--output' in sys.argv:
        output=Path(sys.argv[sys.argv.index('--output')+1])
        output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))
