"""Independent exact determinant checks, including pivot swaps and singularity."""
import random,sys,time
from pathlib import Path
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
from exact_determinant import determinant

def verify():
    started=time.monotonic()
    x,y=sp.symbols('x y')
    tests=[[],[[x]],[[0,x],[y,1]],[[x,y],[2*x,2*y]],
           [[0,x,1],[0,y,2],[1,0,x]],[[x,1,0],[0,0,1],[0,0,y]]]
    rng=random.Random(611)
    for n in range(2,6):
        tests.extend([[[rng.randint(-2,2)*x+rng.randint(-2,2)*y+sp.Rational(rng.randint(-2,2),3)
                       for j in range(n)] for i in range(n)] for _ in range(2)])
    for matrix in tests:
        reference=sp.Matrix(matrix).det(method='domain-ge') if matrix else sp.Integer(1)
        answer=determinant(matrix)
        assert sp.expand(answer-reference)==0
        assert sp.expand(answer+1-reference)!=0
    print(f'PASS: {len(tests)} exact determinant comparisons, seed 611, {time.monotonic()-started:.2f}s')

if __name__=='__main__':
    verify()
