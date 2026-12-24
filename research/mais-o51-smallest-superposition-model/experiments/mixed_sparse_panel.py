"""Instrumented physical-coordinate subpanel searches using the common Taylor tests."""
import physical_diagonal as pd
from physical_diagonal import bounds,stage,emit
import sys
def panel(lo,hi,top):
    assert 1<=lo<hi<=32 and 1<=top<=5
    return [bounds(0,f'{top}/32'),bounds(f'{lo}/32',f'{hi}/32'),bounds('29/100',f'32/{32-top}'),bounds(0,1)]
def split(p):return [2,3,2,3,2,1,3,2,1,3,0,2,3,1,0,2,3,1][len(p)%18]
def run(name,lo,hi,top,depth,budget):
    pd.root=lambda mixed:panel(lo,hi,top)
    pd.split=split
    with stage('mixed-panel',lo=lo,hi=hi,top=top):pd.search(name,True,depth,budget)
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    run(sys.argv[1],*map(int,sys.argv[2:]))
