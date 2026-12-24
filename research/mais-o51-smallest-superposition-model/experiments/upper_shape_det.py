"""Use independent Bernstein tables on natural subtrees instead of one near-zero scale."""
from upper_shape_partition import *
from audit_mixed_strip import independent_table
def run(name):
    src=ROOT_OUT/f'upper-{name}.json';data=json.loads(src.read_text())
    assert data['state']['completed']==data['state']['total']
    paths=data['pending'];tag=data['state']['chart']
    target=ROOT_OUT/f'upper-det-{name}.json';assert not target.exists()
    with stage('build-physical-determinant',chart=tag,total=len(paths)):
        terms=independent_det(tag)
        groups={}
        for p in paths:
            assert len(p)==20,p
            groups.setdefault(p[:6],[]).append(p)
    rows={};pending=[];done=n=0;last=monotonic()
    def checkpoint():
        state=dict(chart=tag,completed=done,total=len(groups),nodes=n,excluded=len(rows),open=len(pending),paths=len(paths))
        emit('det-progress',**state)
        tmp=target.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(parent=hashlib.sha256(src.read_bytes()).hexdigest(),state=state,rows=rows,pending=pending,source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
        os.replace(tmp,target);return state
    def visit(t,e,pre,ids):
        nonlocal n,last
        n+=1
        if monotonic()-last>6:checkpoint();last=monotonic()
        if t.min()>0 or t.max() < -e:
            for p in ids:rows[p]=1 if t.min()>0 else -1
            return
        choices=[]
        for j,prefix in enumerate(pre):
            if len(prefix)==5:continue
            children=[[],[]]
            for p in ids:children[int(bits(p)[j][len(prefix)])].append(p)
            gain=int(np.max(np.abs(np.take(t,-1,axis=j)-np.take(t,0,axis=j))))
            choices.append((gain*(2 if not all(children) else 1),j,children))
        if not choices:pending.extend(ids);return
        _,j,children=max(choices)
        for bit,child in enumerate(downward(t,j)):
            if children[bit]:
                sub=list(pre);sub[j]+=str(bit)
                visit(child,e+t.shape[j]-1,sub,children[bit])
    with stage('upper-determinant',total=len(groups)):
        for prefix,ids in sorted(groups.items()):
            pre=stem(ids)
            raw,err,_=makegrid(terms,pre)
            visit(raw,err,pre,ids);done+=1;checkpoint()
        assert sorted(pending+list(rows))==sorted(paths)
        print(json.dumps(checkpoint()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1])
