"""Instrumented fresh replay of the existing independent coexistence checker."""
import runpy,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import stage

if __name__=='__main__':
    output=ROOT/'certificates/coexistence-broader-validation-v1.json'
    if output.exists():raise RuntimeError('Fresh report required')
    sys.argv=[str(ROOT/'experiments/check_coexistence_cover.py'),'--output',str(output)]
    with stage('independent-coexistence-global-cover-and-false-controls'):
        runpy.run_path(sys.argv[0],run_name='__main__')
