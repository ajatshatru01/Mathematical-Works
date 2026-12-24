"""Exact determinant cover by bounding groups of unresolved mixed leaves."""
from ordinary_exact_rectangle import *
from audit_mixed_strip import independent_det,independent_table
def partition(code,budget):
    data=json.loads((ROOT_OUT/f'mixed-joint-{code}.json').read_text())
    paths=data['pending'];boxes=list(remaining(data))
    with stage('physical-hessian'):
        det=independent_det('mixed')
    tree=[list(range(len(paths)))];resolved=[];unresolved=[];n=0
    with stage('hull-search',total=len(paths)):
        while tree and n<budget:
            ids=tree.pop();n+=1
            box=hullbox([boxes[i] for i in ids])
            z=convert(det,box)
            if z.min()>0 or z.max()<0:
                resolved.append((ids,1 if z.min()>0 else -1))
            elif len(ids)==1:unresolved.extend(ids)
            else:
                # Split at a cut reducing the two opposite-sign supports.
                choices=[]
                for j,(a,b) in enumerate(box):
                    vals=sorted(set(boxes[i][j][0] for i in ids))
                    if len(vals)<2:continue
                    mid=vals[len(vals)//2]
                    left=[i for i in ids if boxes[i][j][0]<mid];right=[i for i in ids if boxes[i][j][0]>=mid]
                    choices.append((float(b-a)*min(len(left),len(right))**.25,left,right))
                _,left,right=max(choices)
                tree.extend(sorted([left,right],key=len))
            emit('partition-progress',visited=n,certified=sum(len(x) for x,_ in resolved),open=len(unresolved),queued=sum(map(len,tree)),total=len(paths))
            tmp=out.with_suffix('.tmp')
            tmp.write_text(json.dumps(dict(resolved=resolved,pending=unresolved+sum(tree,[]),code=code)))
            os.replace(tmp,out)
    print(n,len(resolved),len(unresolved),sum(map(len,tree)),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT_OUT/f'ordinary-det-partition-{sys.argv[1]}.json';assert not out.exists()
    partition(sys.argv[1],int(sys.argv[2]))
