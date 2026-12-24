"""Exact alternative stationarity bases and observable Bernstein traversal.

Every additional exclusion is an exact rational linear combination of the
original necessary stationary equations. No numerical sign is accepted.
The original certified checker is preserved unchanged.
"""
from check_unequal_low_exchange import *
from integer_bernstein_cover import packed,packed_halves
from progress_log import emit
import numpy as np
import time

def observable_cover(tests,box,depth_limit=120):
    arrays=[packed(coefficients(test,box)) for test in tests]
    visited=leaves=0;deepest=0;started=last=time.monotonic()
    def visit(arrays,depth,region):
        nonlocal visited,leaves,deepest,last
        visited+=1;deepest=max(deepest,depth)
        now=time.monotonic()
        if now-last>=10:
            emit('bernstein_progress',visited=visited,leaves=leaves,max_depth=deepest,
                 elapsed_seconds=now-started,current_depth=depth)
            print('Bernstein boxes',visited,'leaves',leaves,'depth',deepest,flush=True)
            last=now
        if any(low.min()>0 for low,high in arrays):leaves+=1;return 1
        arrays=[pair for pair in arrays if pair[1].max()>0]
        if depth>=depth_limit or not arrays:
            raise ValueError('Unresolved exact box '+str(region))
        scores=[max(np.abs(np.diff(low,axis=j)).max()/max(1,np.abs(low).max()) if low.shape[j]>1 else 0
                    for low,high in arrays) for j in range(len(box))]
        axis=int(np.argmax(scores));lo,hi=region[axis];mid=(lo+hi)/2
        return sum(visit(list(kids),depth+1,region[:axis]+[part]+region[axis+1:])
                   for kids,part in zip(zip(*(packed_halves(p,axis) for p in arrays)),[(lo,mid),(mid,hi)]))
    result=visit(arrays,0,list(box))
    emit('bernstein_complete',visited=visited,leaves=leaves,max_depth=deepest,elapsed_seconds=time.monotonic()-started)
    return result

def controls():
    p=poly(d)
    assert observable_cover([p],[(Q(1),Q(2)),unit,unit,unit])==1
    try:observable_cover([-p],[(Q(1),Q(2)),unit,unit,unit])
    except ValueError:pass
    else:raise AssertionError('Accepted false Bernstein sign')

def exclusions(band,boxes,trials):
    rows=systems();K0,T0,B0=rows[0,'++-+']
    witnesses=[(poly(T0.as_expr().subs(dict(zip(VARS,pt)))),poly(B0.as_expr().subs(dict(zip(VARS,pt))))) for pt in trials]
    _,As,Bs=next(z for z in pieces(-1,1,f) if z[0]=='++-+')
    count=0
    for key,(K,T,B) in rows.items():
        with stage('conditioned-low-ray-global-chamber',orientation=key[0],chamber=key[1]):
            print('Global chamber',key,flush=True)
            tests=[(K-I*v.subs(s,S))*T-B*B,TMIN*T-poly(d)*B]
            tests += [(K-K0)*T*Tw+Bw*Bw*T-B*B*Tw for Tw,Bw in witnesses]
            if key[1]=='++++':tests.append(poly(d)*B-poly((1-S)/2)*(T-B*poly(d*d)+B*poly(d)))
            if key[0]==1:
                _,Aw,Bw0=next(z for z in pieces(-1,d*d,g) if z[0]==key[1])
                diff=poly((v.subs(s,S)-(1-S)/3) if key[1]=='++++' else 0)*T*T
                diff+=B*B*poly((Aw-As).subs(s,S))-2*B*T*poly((Bw0-Bs).subs(s,S))
                tests.append(diff)
            active=VARS[:2] if key[1]=='++++' else VARS
            raw=[2*B.diff(x)*T-B*T.diff(x) for x in active]
            anchors=[[Q(54,100),Q(40,100),Q(84,100)]]
            if key[1]=='++-+':anchors+=trials
            for point in anchors:
                at={**dict(zip(VARS,point)),ell:sum(band)/2}
                J=sp.Matrix([[p.diff(x).eval(at) for x in active] for p in raw])
                eq=raw
                if J.det()!=0:
                    W=rounded(J.inv());eq=[sum((raw[j]*W[i,j] for j in range(len(active))),poly(0)) for i in range(len(active))]
                tests += [sign*p for p in eq for sign in (-1,1)]
            domain=[(Q(1,100),Q(1)),unit,unit,band]
            regions=outside_boxes(domain,boxes) if key==(0,'++-+') else [domain]
            for index,region in enumerate(regions):
                print('Exclusion slab',index+1,'of',len(regions),flush=True)
                count+=observable_cover(tests,region)
    return count
