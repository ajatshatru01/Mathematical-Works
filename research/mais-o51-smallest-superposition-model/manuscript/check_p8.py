"""Exact regression checks for the endpoint rules in Section 6."""
from fractions import Fraction as Q

import z3 as z


def check_endpoints():
    s, d, eps = z.Reals("s d eps")
    cases = {
        "empty": (z.BoolVal(False), 0),
        "open": (s < 2, 2),
        "closed": (s <= 2, 2),
        "singleton": (s == 3, 3),
        "disconnected": (z.Or(s < 1, s == 3), 3),
    }
    for name, (predicate, endpoint) in cases.items():
        member = z.And(s > 0, predicate)
        upper = z.ForAll(s, z.Implies(member, s <= d))
        for weak in (True, False):
            near = z.Exists(s, z.And(member, d - eps < s, s <= d if weak else s < d))
            approach = z.ForAll(eps, z.Implies(eps > 0, near))
            cut = z.And(0 <= d, d <= 4, upper, z.Or(d == 0, approach))
            # A strict approach fails at an isolated maximum for every d.
            isolated = name in ("singleton", "disconnected")
            expected = z.BoolVal(False) if isolated and not weak else d == endpoint
            solver = z.Then("qe", "smt").solver()
            solver.add(z.Xor(cut, expected))
            if solver.check() != z.unsat:
                raise AssertionError((name, weak))


def check_forced_tie():
    q, j = Q(2, 5), Q(9, 10)
    variance = q / 3 - q**2 / 4
    trial = Q(20804725511, 252105000000)  # P4 recomputes the full trial cost.
    limit = (j - q) * variance / 2
    if j * variance - trial != Q(372094489, 252105000000):
        raise AssertionError("trial margin")
    if not limit == Q(7, 300) < Q(1, 40) < j * variance:
        raise AssertionError("continuous approach obstruction")
    if not limit / j < Q(1, 40) / j == Q(1, 36) < variance:
        raise AssertionError("exchanged penalty")


if __name__ == "__main__":
    check_endpoints()
    check_forced_tie()
    print(f"Z3 {z.get_version_string()}. Ten endpoint checks and both trial orders passed.")
