"""Exact FLINT rectangle transformation, with no floating-point decisions."""
from mixed_joint_strip import *
from flint import fmpz_mat,fmpz
def convert(terms,box):
    degrees=tuple(map(max,zip(*(e for e,c in terms))))
    arr=np.zeros(tuple(n+1 for n in degrees),dtype=object)
    for e,c in terms:arr[tuple(e)]=int(c)
    for axis,(left,right) in enumerate(box):
        n=degrees[axis];u=lcm(left.denominator,right.denominator)
        a=int(left*u);b=int(right*u)
        # Coefficients of (a+bz)^i(1+z)^(n-i) times u^(n-i).
        M=fmpz_mat([[sum(comb(i,j)*comb(n-i,k-j)*a**(i-j)*b**j for j in range(max(0,k+i-n),min(k,i)+1))*u**(n-i) for i in range(n+1)] for k in range(n+1)])
        cols=np.ascontiguousarray(np.moveaxis(arr,axis,0));values=cols.reshape(n+1,-1)
        for start in range(0,values.shape[1],2048):
            sub=values[:,start:start+2048]
            sub[:]=(M*fmpz_mat(sub.tolist())).tolist()
        arr=np.moveaxis(cols,0,axis)
        emit('rectangle-basis',axis=axis,completed=axis+1,total=4)
    return arr
def remaining(data):
    upper=F(data['upper']);b=[(F(7,16),upper)]+[(F(0),F(1))]*3
    for p in data['pending']:
        box=b.copy()
        for i,bit in enumerate(p):
            j=(1,2,3,0)[i%4];x,y=box[j];mid=(x+y)/2
            box[j]=(x,mid) if bit=='0' else (mid,y)
        yield box
def hullbox(boxes):
    return [(min(v[0] for v in xs),max(v[1] for v in xs)) for xs in zip(*boxes)]
def run(code):
    path=ROOT_OUT/f'mixed-joint-{code}.json';data=json.loads(path.read_text());boxes=list(remaining(data))
    box=hullbox(boxes);print('box',box,flush=True)
    inp=ROOT_OUT/'schur-mixed-v1.json';det=json.loads(inp.read_text())['det']
    with stage('exact-determinant-rectangle',boxes=len(boxes)):
        arr=convert(det,box)
        print('strict sign',arr.min()>0,arr.max()<0,flush=True)
        return dict(parent=hashlib.sha256(path.read_bytes()).hexdigest(),box=[[str(x),str(y)] for x,y in box],lower=str(arr.min()),upper=str(arr.max()),source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    out=ROOT_OUT/f'mixed-rectangle-{sys.argv[1]}.json';assert not out.exists()
    out.write_text(json.dumps(run(sys.argv[1])))
