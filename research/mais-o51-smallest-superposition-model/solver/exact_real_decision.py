"""Exact QF polynomial decision with a CAD fallback for solver UNKNOWN.

Neither time limits nor a numeric tolerance decide a mathematical claim.
The fallback returns an exact sample or exhausts the sign-invariant cells.
"""
import z3
from progress_log import stage,emit


class ExactModel:
    def __init__(self, variables, values):
        self.substitution=tuple(zip(variables,values))

    def eval(self, expression, model_completion=False):
        return z3.simplify(z3.substitute(expression,*self.substitution))


def cad_decide(constraints):
    from z3.z3util import get_vars
    from algebraic_fiber_v2 import cad_geometry
    from critical_value_selector import number
    from disappearance_selector import read_value
    variables=tuple(sorted(set(v for c in constraints for v in get_vars(c)),key=str))
    if not variables:
        answer=z3.simplify(z3.And(*constraints))
        if z3.is_false(answer):return None
        if not z3.is_true(answer):raise ArithmeticError('Nonconstant closed formula')
        return ExactModel((),())
    result=cad_geometry(constraints,variables)
    if result['count']==0:return None
    point=result['cells'][0]['sample']
    model=ExactModel(variables,tuple(number(read_value(x)) for x in point))
    if not z3.is_true(model.eval(z3.And(*constraints))):raise ArithmeticError('CAD sample failed original constraints')
    return model


def decide(constraints,context):
    solver=z3.SolverFor('QF_NRA');solver.add(*constraints)
    with stage('exact-real-feasibility',**context):result=solver.check()
    emit('exact-real-decision',result=str(result),**context)
    if result==z3.unknown:
        emit('exact-real-CAD-fallback',reason=solver.reason_unknown(),**context)
        return cad_decide(constraints)
    if result==z3.unsat:return None
    model=solver.model()
    if not z3.is_true(model.eval(z3.And(*constraints),model_completion=True)):
        raise ArithmeticError('Returned model failed exact constraints')
    return model
