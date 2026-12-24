"""Search for replayable bias brackets; numerical hints carry no proof weight."""
from pathlib import Path
from fractions import Fraction as Q
import sys,json,time
import flint
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
flint.ctx.dps=40
import coexistence_replay_kernel as k
from certified_global import _G_lower_point
import numpy as np
from verify_coexistence_window import UPPER,WINDOW,verify as verify_window

def scalar_min(lo,hi):
    if lo<=1<=hi:return Q(0)
    if hi<1:return Q(7,75)*(1-hi)**2
    return Q(2,15)*(lo-1)**2/(lo+1)**2

def lower(box):
    tl,th,al,ah=box
    return scalar_min(al,ah)+scalar_min(tl*tl/ah,th*th/al)+tl*tl*Q(333,5000)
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
        tree=rec(-ab[1],Q(1,5),0)
        if tree is not None:return {'coordinate':coordinate,'tree':tree}
    return None

def hints(box,sign):
    t,a=k.interval(*box[:2]),k.interval(*box[2:]); c=t*t/a
    tm,am=k.arb(t.mid()),k.arb(a.mid()); cm=tm*tm/am
    brackets=[]
    for alpha,mid in ((a,am),(c,cm)):
        _,hint=_G_lower_point(k.S,k.arb(2)/5,k.arb(1)/5,k.arb(7)/75,mid,sign*tm,sign)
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
    if bound>UPPER: return leaf('scalar',lower=str(bound))
    brackets=hints(box,sign)
    if brackets:
        why=k.reason(box,sign,brackets)
        if why: return leaf(why,brackets=brackets)
        data=k.gradient_data(box,sign,brackets)
        try:
            inverse=np.linalg.inv(np.array([[float(e.mid()) for e in row] for row in data[3]]))
        except np.linalg.LinAlgError:
            inverse=[]
        for row in inverse:
            scale=max(abs(e) for e in row)
            if not np.isfinite(scale) or scale==0:continue
            coefficients=[str(Q(int(round(e/scale*10**10)),10**10)) for e in row]
            value=k.linear_gradient(data,coefficients)
            if value.is_finite() and not value.contains(0):
                return leaf('linear_gradient',brackets=brackets,row=coefficients)
    if sign>0:
        bc=positive_cover(box)
        if bc:return leaf('positive_bias_cover',**bc)
    if depth>=48 or time.monotonic()-START>900:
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
    verify_window()
    boxes=[WINDOW]
    trees=[]
    previous={}
    if '--resume' in sys.argv:
        old=json.loads((ROOT/'certificates'/'coexistence-three-fifths-cover.json').read_text())
        previous={tuple(map(Q,e['box'])):e for e in old['trees']}
    for box in boxes:
        if box in previous:
            e=previous[box]
            trees.append({'box':e['box'],'positive':refine(e['positive'],box,1),
                          'negative':refine(e['negative'],box,-1)})
        else:
            trees.append({'box':list(map(str,box)), 'positive':build(box,1),'negative':build(box,-1)})
    out={'schema':'coexistence-three-fifths-cover-v1','dps':40,'root':list(map(str,WINDOW)),'upper':str(UPPER),'counts':COUNTS,'local_box':k.LOCAL,'trees':trees}
    (ROOT/'certificates'/'coexistence-three-fifths-cover.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('FINISHED',COUNT,COUNTS,round(time.monotonic()-START,1),flush=True)
