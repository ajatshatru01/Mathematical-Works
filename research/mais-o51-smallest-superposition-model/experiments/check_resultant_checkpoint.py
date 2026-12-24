"""Exact cache reuse, variable-renaming invariance and corruption rejection."""
from pathlib import Path
import sys,os,tempfile,json
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
from exact_resultant import resultant

def verify():
    root=Path(__file__).resolve().parent/'output'
    root.mkdir(exist_ok=True)
    old=os.environ.get('MAIS_RESULTANT_CACHE')
    try:
        with tempfile.TemporaryDirectory(dir=root) as directory:
            os.environ['MAIS_RESULTANT_CACHE']=directory
            x,y,u,v=sp.symbols('x y u v')
            a=resultant(x*x-y,x-2,x)
            assert sp.expand(a-(4-y))==0
            assert resultant(x*x-y,x-2,x)==a
            assert resultant(u*u-v,u-2,u)==4-v
            assert len(list(Path(directory).glob('*.json')))==1
            p=next(Path(directory).glob('*.json'))
            data=json.loads(p.read_text());data['terms'][0][1]='999'
            p.write_text(json.dumps(data))
            try:
                resultant(x*x-y,x-2,x)
            except ValueError:
                pass
            else:
                raise AssertionError('Accepted corrupt checkpoint')
    finally:
        if old is None:
            os.environ.pop('MAIS_RESULTANT_CACHE',None)
        else:
            os.environ['MAIS_RESULTANT_CACHE']=old
    print('PASS: checkpoint reuse, variable renaming, corruption rejection')

if __name__=='__main__':
    verify()
