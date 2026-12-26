"""Refresh the development progress table from audited case builds."""
from pathlib import Path
import argparse

from run_m9_18_lean import MODULES, ROOT, inspect, load

NOTES = ROOT / "formal/milestone-9-18-cases.md"
START = "<!-- case-progress-start -->"
END = "<!-- case-progress-end -->"


def counter(done, total):
    assert 0 <= done <= total
    return f"`{'█' * done}{'░' * (total - done)}` {done}/{total} | {total - done}"


def report(dev, tags):
    dev = dev.resolve()
    assert len(tags) == len(MODULES) == len(set(MODULES))
    compiler = load(dev / tags[0] / ("MaisO51." + MODULES[0]) / "completion.json")["command"][0]
    total = 0
    for name, tag in zip(MODULES, tags, strict=True):
        _, theorems = inspect(dev / tag, name, compiler, 1, 1)
        total += len(theorems)
    names = set(MODULES)
    def count(prefix, n):
        return sum(prefix + str(i) in names for i in range(n))
    fixed = len(names & {"FifthGlobal", "ThirdGlobal", "FourGlobal", "HalfGlobal", "TieGlobal"})
    sections = int("RayUnique0" in names) + sum("RayPositive" + str(i) in names for i in range(1, 11))
    return f"""{START}
## Lean verification progress

**{len(names)} case modules and {total:,} theorems** passed individual builds and
the ordered source and axiom audit. The milestone remains open.
Each block counts one completed item within its row. Rows overlap
and have different costs, so they cannot be added into a percentage.

| Check | Passed | Left |
|---|---|---:|
| Fixed global winner counts | {counter(fixed, 5)} |
| Strict restricted comparisons | {counter(5 if "HalfTrials" in names else 0, 5)} |
| Coexistence ray, side exclusions | {counter(count("RaySide", 10), 10)} |
| Coexistence ray, exterior coverage | {counter(count("RayOuter", 11), 11)} |
| Coexistence ray, matrix tests | {counter(count("RayMatrix", 11), 11)} |
| Coexistence ray, uniqueness intervals | {counter(sections, 11)} |
| Coexistence ray, all penalties and reciprocal | {counter(int("RayGlobal" in names), 1)} |
| Activation root, bounds and contraction theorem | {counter(len(names & {"CubeBounds", "CubeFixed"}), 2)} |
| Activation root, coefficient test and equation identities | {counter(len(names & {"ActData", "ActIdentity"}), 2)} |
| Activation root, uniqueness in the original box | {counter(int("ActBox" in names), 1)} |
| Near-equal ray, global exchange and activation counts | {counter(0, 2)} |
| Near-equal ray, cutoff and tail | {counter(int("LowEnd" in names), 1)} |
| Near-equal ray, full seven-section count theorem | {counter(0, 1)} |
| Equal-importance regimes fully proved | {counter(0, 6)} |
| Sparse ray, cutoff bounds and uniqueness | {counter(0, 2)} |
| Singular example, isolation, nullity and global comparison | {counter(0, 3)} |
| Final milestone integration and verification | {counter(0, 1)} |

The coexistence ray is (3/5,9/10). {"All winner counts are proved." if "RayGlobal" in names else "Its cutoff and tail counts are proved."}
The near-equal ray is (3/10,99999/100000). Its cutoff and tail counts
are proved. The axis-only ray and reciprocal transport are complete.
Open work includes the equal-importance diagram, near-equal exchange
and activation, sparse uniqueness, the singular example and final integration.
See the proofs and open comparisons below for the precise scope.
{END}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("development", type=Path)
    parser.add_argument("tags", type=Path, help="one build directory name per module in driver order")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    out = report(args.development, args.tags.read_text(encoding="utf8").split())
    print(out)
    if args.write:
        old = NOTES.read_text(encoding="utf8")
        assert old.count(START) == old.count(END) == 1
        head, rest = old.split(START)
        NOTES.write_text(head + out + rest.split(END)[1], encoding="utf8", newline="\n")


if __name__ == "__main__":
    main()
