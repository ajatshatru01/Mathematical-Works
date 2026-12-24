"""Recheck the nine certificate test modules with the production interpreter."""
import sys,unittest,json
from pathlib import Path
from progress_log import stage,emit
ROOT=Path(__file__).resolve().parents[1]
def verify():
    names='test_exact_certificate_rules test_axis_family test_exact_tie test_singular_replay test_global_replay_guards test_algebraic_coverage test_algebraic_axis test_mais_global_replay test_target_replay_rules'.split()
    count=0
    with stage('certificate-rules',total=len(names)):
        for i,name in enumerate(names,1):
            suite=unittest.defaultTestLoader.loadTestsFromName(name)
            result=unittest.TextTestRunner(verbosity=2,stream=sys.stdout).run(suite)
            assert result.testsRun>0 and result.wasSuccessful() and not result.skipped and not result.expectedFailures
            count+=result.testsRun
            emit('module-verified',completed=i,total=len(names),module=name,tests=count)
    assert count==80
    return {'modules':names,'tests':count}
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    print(json.dumps(verify()))
