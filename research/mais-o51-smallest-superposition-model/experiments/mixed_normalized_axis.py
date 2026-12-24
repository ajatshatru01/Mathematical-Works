"""Profile over a,b_s,b_w at fixed weak squared signal, on both q/t^2 charts."""
from mixed_axis_jet import *
from fractions import Fraction as Q
from collections import Counter
import os
ctx.prec=192
def compile_poly(f,large):
    f=sp.together(sp.cancel(f))
    var=[r if large else t,l,w,h,x,u,B,k,a]
    def horner(g):
        p=sp.Poly(g,*var,domain=sp.ZZ)
        def rec(items):
            if not items[0][0]:return str(int(items[0][1]))
            parts={}
            for e,c in items:parts.setdefault(e[0],[]).append((e[1:],c))
            j=len(var)-len(items[0][0])
            s=rec(parts[max(parts)])
            for i in range(max(parts)-1,-1,-1):
                s='('+s+'*v[%d]'%j+('+'+rec(parts[i]) if i in parts else '')+')'
            return s
        return rec(p.terms())
    return eval('lambda v: ('+horner(sp.numer(f))+')/('+horner(sp.denom(f))+'*arb(1))',{'arb':arb})
def tables(large,ind=False):
    out=[]
    for weak in [False,True]:
        ps=expr(weak,large,not ind)
        if not weak:
            T=r*l if large else t
            normalized=sp.cancel((ps['bias']-(a-1))/T**2+x)
            for axis in ([r,l] if large else [t,l]):
                assert sp.denom(normalized).subs(axis,0)!=0,normalized
            assert sp.cancel(normalized.diff(h)-ps['bb'])==0
            ps['bias']=normalized
        ps['slope']=ps['ratio'].diff(x);ps['const']=ps['ratio'].subs(x,0)
        assert sp.cancel(ps['ratio']-x*ps['slope']-ps['const'])==0
        if large and not weak:
            for i in ('3','4'):
                ps[i]=sp.cancel(ps[i]/l**2)
                assert sp.denom(ps[i]).subs(l,0)!=0
        out.append({i:compile_poly(f,large) for i,f in ps.items()})
        emit('scalar-table',large=large,weak=weak,entries=len(ps))
    return out
def cut(data,large,X):
    v=list(X);R,L,W,H,Y,U,V,K,C=v
    if large:
        if R>0:
            cap=min(arb('4/27')/R.lower(),arb('5/32')/R.lower()**2)
            if L>cap:return 'domain'
            L=v[1]=L.intersection(arb(0).union(cap))
        if L>0:
            cap=min(arb('4/27')/L.lower(),(arb('5/32')/L.lower()).sqrt())
            if R>cap:return 'domain'
            R=v[0]=R.intersection(arb(0).union(cap))
    T=R*L if large else R
    R0=R if large else T*L
    Q0=R*T if large else R*R*L
    if T>arb('4/27') or Q0>arb('5/32'):return 'domain'
    if W<Q0*C/16:return 'importance'
    if large and R*K>1-T/C:return 'chamber'
    s0,w0=data
    def joint(key):return s0[key](v)+W*w0[key](v)
    class Empty(Exception):pass
    def meet(i,value):
        if not v[i].overlaps(value):raise Empty()
        v[i]=v[i].intersection(value)
    try:
        for i in range(3):
            meet(8,1+T*T*v[4])
            if T>v[8]/8:return 'ratio-domain'
            if R0*(v[8]+T)>2:return 'ratio-domain'
            meet(7,(1-T*T/v[8])/2+bounds(0,1)*(1/(2*(1-Q0)**2)-(1-T*T/v[8])/2))
            if not w0['bias'](v).contains(0):return 'weak-bias'
            if not w0['bb'](v)>0:return None
            meet(7,v[7].mid()-w0['bias'](v[:7]+[v[7].mid(),v[8]])/w0['bb'](v))
            slope=joint('slope')
            if slope.contains(0):return None
            meet(4,-joint('const')/slope)
            if not s0['bias'](v).contains(0):return 'strong-bias'
            if not s0['bb'](v)>0:return None
            meet(3,v[3].mid()-s0['bias'](v[:3]+[v[3].mid()]+v[4:])/s0['bb'](v))
    except Empty:return 'stationarity'
    if not s0['bb'](v)>0 or not w0['bb'](v)>0:return None
    def reduce(f,i):return f['a'+i](v)-f['ab'](v)*f['b'+i](v)/f['bb'](v)
    pivot=reduce(s0,'a')+W*reduce(w0,'a')
    if not pivot>0:return None
    v[5]=-(reduce(s0,'c')+W*reduce(w0,'c'))/pivot
    def velocity(f):return -(f['bc'](v)+f['ba'](v)*v[5])/f['bb'](v)
    vs,vw=velocity(s0),velocity(w0)
    if not large:
        det=joint('cc')+joint('ac')*v[5]+Q0*(s0['bc'](v)*vs+W*w0['bc'](v)*vw)
    else:
        det=joint('cc')+L**2*(joint('ac')*v[5]+Q0*s0['bc'](v)*vs)+L*W*w0['bc'](v)*vw
    if not det.contains(0):return 'fold'
    def part(f,vel,key):
        v[6]=vel
        return f[key](v)
    M=part(s0,vs,'3');N=part(w0,vw,'3')
    if large and R>0 and N>0 and N+min(arb(0),M.lower())*16*L/(R**2*v[8])>0:return 'axis-cubic'
    if large and ((M>0 and N>0) or (M<0 and N<0)):return 'same'
    if not ((L*L if large else 1)*M+W*N).contains(0):return 'cubic'
    if (L*L if large else 1)*part(s0,vs,'4')+W*part(w0,vw,'4')<0:return 'fourth'
def root(large):
    return [bounds(0,'5/2' if large else '4/27'),bounds(0,1),bounds(0,'26/25'),bounds(0,5),bounds(-4,5),arb(0),arb(0),bounds('49/100','71/100'),bounds('4/5','32/27')]
def parts(box,j):
    y=box[j]
    return [box[:j]+[e.union(y.mid())]+box[j+1:] for e in (y.lower(),y.upper())]
def search(large,depth,budget,name):
    out=ROOT/'experiments/output'/f'mixed-corner-{name}.json';assert not out.exists()
    with stage('derive-profile',large=large):data=tables(large)
    rows={};pending=[];n=0;last=monotonic();todo=[('',root(large))]
    def save():
        state=dict(visited=n,open=len(pending),queued=len(todo),counts=dict(Counter(rows.values())))
        emit('profile',**state)
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(dict(state=state,rows=rows,pending=pending,queue=[p for p,_ in todo],large=large,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        from time import sleep
        for attempt in range(20):
            try:os.replace(tmp,out);return state
            except PermissionError:
                emit('retry-checkpoint',attempt=attempt+1)
                if attempt==19:raise
                sleep(0.25)
    with stage('cover',large=large,depth=depth,budget=budget):
        while todo and n<budget:
            p,X=todo.pop();n+=1
            why=cut(data,large,X)
            if why:rows[p]=why
            elif len(p)>=depth:pending.append(p)
            else:
                axis=([1,0,0,2,1,0,2] if large else [2,1,2,0,1,2,0])[len(p)%7]
                if large and len(p)>10 and X[0]>1:axis=[1,0,2,1,0][len(p)%5]
                left,right=parts(X,axis);todo.extend([(p+'1',right),(p+'0',left)])
            if n%2000==0 or monotonic()-last>6:save();last=monotonic()
        print(json.dumps(save()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    search(bool(int(sys.argv[1])),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
