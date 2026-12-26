"""Replay 9.1 with a portable historical transcript. The original receipt stays intact."""
import argparse
from pathlib import Path

import check_m9_1_baseline as baseline

PUBLIC = baseline.ROOT / "results/review-lean-public.txt"
DIGEST = "a4e656cf2eb136ce90c1a90a38d9ab9bf26d43edba4c092b714b8600bbe2a98f"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", type=Path, required=True)
    args = parser.parse_args()
    expected = baseline.data(baseline.REPORT)
    original = baseline.HISTORY
    hashes = expected["source_sha256"]
    original_hash = hashes.pop(original.relative_to(baseline.ROOT).as_posix())
    if original.exists():
        baseline.require(baseline.sha(original) == original_hash, "Original transcript changed")
        lines = original.read_bytes().splitlines(keepends=True)
        baseline.require(lines[1].startswith(b"Working directory: "), "Unexpected header")
        lines[1] = b"Working directory: formal (relative to repository root)\n"
        baseline.require(b"".join(lines) == PUBLIC.read_bytes(), "Transcript mismatch")
    baseline.require(baseline.sha(PUBLIC) == DIGEST, "Public transcript changed")
    hashes[PUBLIC.relative_to(baseline.ROOT).as_posix()] = DIGEST
    baseline.HISTORY = PUBLIC
    baseline.require(baseline.verify(args.run_dir.resolve()) == expected, "Public baseline mismatch")
    print("9.1 passed with the public transcript. Only its working directory line was replaced.")


if __name__ == "__main__":
    main()
