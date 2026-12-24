"""Rigorous competitive common-chart exclusions on closed S,d panels."""
from mixed_joint_strip import *
from itertools import product
def cover():
    with stage('physical-common-polynomials'):
        tests=global_tests(normalized('strong'),normalized('common'))
        ps={k:tests[k]*(1 if k in ('E','gap1','gap2') else -1) for k in ('E','gap1','gap2','penalty','P','R','swap')}
        deg=tuple(map(max,zip(*(p.degree_list() for p in ps.values()))))
    results=[]
    for top,width in [(F(1,2),F(1,4)),(F(1,4),F(3,8)),(F(3,4),F(1,8)),(F(7,8),F(1,16)),(F(15,16),F(1,32))]:
        with stage('common-panel',upper=str(top),ratio=str(width)):
            box=[(0,top),(0,width),(0,1),(0,1)]
            tab={k:coefficients(p,box,degrees=deg) for k,p in ps.items()}
            ends=[(0,1,2)]*2+[(0,1,1)]*2
            stack=[('',tab,ends)];rows={};pending=[];n=0
            while stack:
                path,t,e=stack.pop();n+=1;why=None
                if positive(t['E'],e) or positive(-t['E'],e):why=('E',)
                else:
                    for key,z in t.items():
                        if key=='E':continue
                        if positive(z,e) or (key in ('P','R','penalty') and z.min()>=0):why=(key,'0');break
                        u=sep(z,t['E'])
                        if u is not None:why=(key,u);break
                if why:rows[path]=why
                elif len(path)>=20 or n>=500:
                    pending.append(path);pending.extend(p for p,_,_ in stack);break
                else:
                    axis=(0,1,2,3)[len(path)%4];a,b,c=e[axis]
                    pairs={k:halves(v,axis) for k,v in t.items()}
                    for bit in (0,1):
                        bb=list(e);bb[axis]=(a+b,2*b,2*c) if bit else (2*a,a+b,2*c)
                        stack.append((path+str(bit),{k:v[bit] for k,v in pairs.items()},bb))
                if n%100==0:emit('panel-progress',visited=n,excluded=len(rows),queued=len(stack))
            accounting([dict(path=p) for p in rows],pending)
            emit('panel-finished',visited=n,excluded=len(rows),pending=len(pending),upper=str(top),ratio=str(width))
            results.append(dict(top=str(top),width=str(width),rows=rows,pending=pending))
            target.write_text(json.dumps(results,indent=2))
if __name__=='__main__':
    assert __debug__
    target=ROOT_OUT/'ordinary-common-panels-v1.json';assert not target.exists()
    cover()
