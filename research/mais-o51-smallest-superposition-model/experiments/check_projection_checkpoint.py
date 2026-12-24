"""Exact layer reuse, different input separation, and corruption rejection."""
import os,json,sys,tempfile
from pathlib import Path
from unittest.mock import patch
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
import threshold_cells as tc

def verify():
    x,y=sp.symbols('x y')
    root=Path(__file__).resolve().parent/'output'
    root.mkdir(exist_ok=True)
    old=os.environ.get('MAIS_PROJECTION_CACHE')
    try:
        with tempfile.TemporaryDirectory(dir=root) as cache:
            os.environ['MAIS_PROJECTION_CACHE']=cache
            polys=(x*x-y,x-y)
            expected=tc.project(polys,x)
            with patch.object(tc,'_project_uncached',side_effect=AssertionError('recomputed cached layer')):
                assert tc.project(polys,x)==expected
            assert tc.project((x*x-y-1,),x)!=expected
            for path in Path(cache).glob('*.json'):
                record=json.loads(path.read_text());record['checksum']='corrupt'
                path.write_text(json.dumps(record))
            try:
                tc.project(polys,x)
            except ValueError:
                pass
            else:
                raise AssertionError('Accepted corrupt projection cache')
    finally:
        if old is None: os.environ.pop('MAIS_PROJECTION_CACHE',None)
        else: os.environ['MAIS_PROJECTION_CACHE']=old
    print('PASS: exact projection reuse without recomputation, distinct inputs, corrupt cache rejection')

if __name__=='__main__':
    verify()
