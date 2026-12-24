"""Replay full coexistence coverage without importing the search generator."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,subprocess,copy,time
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
flint.ctx.dps=60
import half_endpoint_kernel as k
from verify_half_endpoint_window import WINDOW,UPPER,verify as verify_window
from interval_stationary_replay import verify as verify_root

def scalar_min(lo,hi):
    if lo<=1<=hi:return Q(0)
    if hi<1:return Q(5,48)*(1-hi)**2
    return Q(1,6)*(lo-1)**2/(lo+1)**2

def replay(cert):
    flint.ctx.dps=60
    verify_window()
    if cert['schema']!='half-endpoint-cover-v1':
        raise ValueError('Wrong schema/local region')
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
            lb=scalar_min(a0,a1)+scalar_min(t0*t0/a1,t1*t1/a0)+t0*t0*Q('0.0468286792')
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
            visit_bias(node['tree'],-ab[1],Q(1,4),0)
        else:raise ValueError('Unresolved or unknown leaf')
        counts[why]=counts.get(why,0)+1
    for i,entry in enumerate(cert['trees']):
        box=tuple(map(Q,entry['box']))
        visit(entry['positive'],box,1,0);visit(entry['negative'],box,-1,0)
        if i%200==0:print('Replay',i,'/',len(cert['trees']),flush=True)
    return counts

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    cert=json.loads((ROOT/'certificates/half-endpoint-cover.json').read_text())
    counts=replay(cert)
    if counts.get('local',0):raise ValueError('No non-axis minimizing region permitted')
    report={'status':'verified','parameters':['1/2','1','5*sqrt(10)/48-235/768'],'axis_only':True,'counts':counts}
    if '--output' in sys.argv:Path(sys.argv[sys.argv.index('--output')+1]).write_text(json.dumps(report,indent=2)+'\n')
    print(report)
