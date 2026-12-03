"""Search for replayable bias brackets; numerical hints carry no proof weight."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,time
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
import target_replay_kernel as k
from certified_global import _G_lower_point
from build_target_cover import lower
flint.ctx.dps=40
START=time.monotonic(); COUNT=0; COUNTS={}

def positive_cover(box):
    t0,t1,a0,a1=box
    for coordinate,ab in ((0,(a0,a1)),(1,(t0*t0/a1,t1*t1/a0))):
        used=[0]
        def rec(lo,hi,depth):
            used[0]+=1
            why=k.positive_bias_leaf(ab,(t0,t1),(lo,hi))
            if why:return {'leaf':why}
            if depth>=14 or used[0]>100:return None
            mid=(lo+hi)/2
            l=rec(lo,mid,depth+1)
            if l is None:return None
            r=rec(mid,hi,depth+1)
            if r is None:return None
            return {'cut':str(mid),'left':l,'right':r}
        tree=rec(-ab[1],Q(1,4),0)
        if tree is not None:return {'coordinate':coordinate,'tree':tree}
    return None

def hints(box,sign):
    t,a=k.interval(*box[:2]),k.interval(*box[2:]); c=t*t/a
    tm,am=k.arb(t.mid()),k.arb(a.mid()); cm=tm*tm/am
    brackets=[]
    for alpha,mid in ((a,am),(c,cm)):
        _,hint=_G_lower_point(k.S,k.S,k.arb(1)/4,k.arb(5)/48,mid,sign*tm,sign)
        center=float(hint.mid())
        width=max(float(alpha.rad()+t.rad())*2,1e-9)
        chosen=None
        for _ in range(8):
            ends=[str(Q(center-width)),str(Q(center+width))]
            if k.verify_bias(alpha,t,ends,sign) is not None:
                chosen=ends; break
            width*=1.7
        if chosen is None: return None
        brackets.append(chosen)
    return brackets

def build(box,sign,depth=0):
    global COUNT
    COUNT+=1
    if COUNT%500==0: print(COUNT,COUNTS,round(time.monotonic()-START,1),flush=True)
    def leaf(tag,**kwargs):
        COUNTS[tag]=COUNTS.get(tag,0)+1
        return {'leaf':tag,**kwargs}
    if box[3]<box[0]: return leaf('outside_orientation')
    bound=lower(box)
    if bound>Q(91,1000): return leaf('scalar',lower=str(bound))
    brackets=hints(box,sign)
    if brackets:
        why=k.reason(box,sign,brackets)
        if why: return leaf(why,brackets=brackets)
    if sign>0:
        bc=positive_cover(box)
        if bc:return leaf('positive_bias_cover',**bc)
    if depth>=28 or time.monotonic()-START>900:
        return leaf('pending')
    axis=0 if box[1]-box[0]>=box[3]-box[2] else 1
    i=axis*2; mid=(box[i]+box[i+1])/2
    l,r=list(box),list(box); l[i+1]=mid;r[i]=mid
    return {'axis':axis,'cut':str(mid),'left':build(tuple(l),sign,depth+1),'right':build(tuple(r),sign,depth+1)}

def refine(node,box,sign):
    def only_pending(n):
        if 'leaf' in n:return n['leaf']=='pending'
        return only_pending(n['left']) and only_pending(n['right'])
    if only_pending(node):return build(box,sign)
    if 'leaf' in node:return node
    i=node['axis']*2;mid=Q(node['cut']);l,r=list(box),list(box);l[i+1]=mid;r[i]=mid
    return {'axis':node['axis'],'cut':node['cut'],
            'left':refine(node['left'],tuple(l),sign),'right':refine(node['right'],tuple(r),sign)}

def pending(node,box):
    if 'leaf' in node:
        if node['leaf']=='pending': yield box
        return
    i=2*node['axis'];mid=Q(node['cut']);l,r=list(box),list(box);l[i+1]=mid;r[i]=mid
    yield from pending(node['left'],tuple(l));yield from pending(node['right'],tuple(r))

if __name__=='__main__':
    assert k.local_box_valid(),'Local convexity certificate failed'
    scalar=json.loads((ROOT/'certificates'/'target-scalar-cover.json').read_text())
    boxes=list(pending(scalar['tree'],tuple(map(Q,scalar['root']))))
    trees=[]
    previous={}
    if '--resume' in sys.argv:
        old=json.loads((ROOT/'certificates'/'target-bias-cover.json').read_text())
        previous={tuple(map(Q,e['box'])):e for e in old['trees']}
    for box in boxes:
        if box in previous:
            e=previous[box]
            trees.append({'box':e['box'],'positive':refine(e['positive'],box,1),
                          'negative':refine(e['negative'],box,-1)})
        else:
            trees.append({'box':list(map(str,box)), 'positive':build(box,1),'negative':build(box,-1)})
    out={'schema':'target-bias-cover-v1','dps':40,'counts':COUNTS,'local_box':k.LOCAL,'trees':trees}
    (ROOT/'certificates'/'target-bias-cover.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('FINISHED',COUNT,COUNTS,round(time.monotonic()-START,1),flush=True)
