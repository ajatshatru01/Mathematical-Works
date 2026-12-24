"""Cross-check the three sparse reports, input hashes and projection sizes."""
from pathlib import Path
import json,hashlib,sys,copy
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage,emit
def digest(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def verify(z):
    assert z['bounds'][0]==[1376,2660]
    for deg,bits in z['scalars'].values():
        assert all(x<=12 and y<=65536 for x,y in (deg,bits))
    assert z['quartic']==z['bounds'][0]
    assert len(z['bounds'])==4
    for (d,b),(D,B) in zip(z['bounds'],z['bounds'][1:]):
        assert D>=8*d*d
        assert B>=4*d*(2*b+(2*d).bit_length()+(4*d).bit_length())
    assert z['exponent']>=z['bounds'][-1][1]+1
def run():
    with stage('verify-sparse-reports'):
        hashes={}
        for name,script in [('sparse-singular-limit','audit_sparse_singular_limit'),('sparse-transverse-orders','audit_sparse_transverse'),('sparse-limit-height','sparse_limit_height')]:
            file=ROOT/f'certificates/{name}-v1.json';z=json.loads(file.read_text())
            assert z['source']==digest(ROOT/f'experiments/{script}.py')
            hashes[name]=digest(file)
        verify(z)
        for field in ('exponent','degree','height'):
            bad=copy.deepcopy(z)
            if field=='exponent':bad[field]-=1
            else:bad['bounds'][2][int(field=='height')]-=1
            try:verify(bad)
            except AssertionError:emit('rejected',claim=field)
            else:raise AssertionError('false height claim')
        return dict(hashes=hashes,rejected=['exponent','degree','height'],source=digest(Path(__file__)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/sparse-limit-reports-v1.json';assert not out.exists()
    r=run();out.write_text(json.dumps(r,indent=2));print(json.dumps(r))
