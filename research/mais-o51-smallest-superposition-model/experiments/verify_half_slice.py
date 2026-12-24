"""Execute and certify Milestone 3.2 (Milestone B) & Task 4.2 for S=1/2, I=1, lambda > 0."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import time
import flint

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "phase_diagram"))
sys.path.insert(0, str(ROOT / "experiments"))

import half_slice_solver as hs


def main() -> None:
    t0 = time.monotonic()
    print("=== [1/5] Exact Landmarks at S=1/2, I=1 ===", flush=True)
    lm = hs.exact_half_landmarks(dps=80)
    print(f"  v        = {lm['v']}", flush=True)
    print(f"  U_a      = {lm['U_a_expr']} ({lm['U_a_arb']})", flush=True)
    print(f"  lam_loc  = {lm['lam_loc_expr']} ({lm['lam_loc_arb']})", flush=True)
    print(f"  lam_sym  = {lm['lam_sym_arb']}", flush=True)
    print(f"  r_sym    = {lm['r_sym_arb']}", flush=True)
    print(f"  lam_sym poly = {lm['lam_sym_poly']}", flush=True)

    print("=== [2/5] C5 Small-t Continuation & Uniqueness on 0 < t <= 0.025 ===", flush=True)
    c5 = hs.certify_C5_small_t_regime(dps=80)
    print(" ", json.dumps(c5), flush=True)

    print("=== [3/5] Crossover Transition lam_tr in (0.023, lam_sym) ===", flush=True)
    tr = hs.certify_transition_crossover(dps=80)
    print(" ", json.dumps(tr), flush=True)

    print("=== [4/5] C3 Large-t Envelope H_{1/2,1}(t) on [0.638, U_a] ===", flush=True)
    c3 = hs.certify_C3_large_t_envelope(dps=36)
    print(" ", json.dumps(c3), flush=True)

    print("=== [5/5] C4 Middle-t Exclusion [0.025, 0.638] & C1/C2 Anchors ===", flush=True)
    c4 = hs.certify_C4_middle_t_exclusion(dps=36)
    print("  C4:", json.dumps(c4), flush=True)
    c12 = hs.certify_C1_C2_anchors(cert_dir=ROOT / "certificates", dps=60)
    for key in ("lam_loc_certificate", "lam_023_certificate"):
        c12[key] = Path(c12[key]).resolve().relative_to(ROOT.resolve()).as_posix()
    print("  C1/C2:", json.dumps(c12), flush=True)

    # CLI independent replay checks on saved anchor certificates
    for fname in ("slice-half-1-lam_loc.json", "slice-half-1-023.json"):
        fpath = ROOT / "certificates" / fname
        proc = subprocess.run(
            [sys.executable, str(ROOT / "experiments" / "check_global_certificate.py"), str(fpath)],
            check=True,
            capture_output=True,
            text=True,
        )
        cli = json.loads(proc.stdout)
        assert cli["verified"] is True
        print(f"  CLI replay verified {fname}: {cli}", flush=True)

    summary = {
        "status": "EXACT_COMPUTATIONAL_CERTIFICATE",
        "certified": True,
        "slice": {"S": "1/2", "I": "1", "lam_domain": "(0, inf)"},
        "landmarks": {
            "v": str(lm["v"]),
            "U_a": str(lm["U_a_expr"]),
            "lam_loc": str(lm["lam_loc_expr"]),
            "lam_loc_arb": str(lm["lam_loc_arb"]),
            "lam_sym_poly": str(lm["lam_sym_poly"]),
            "lam_sym_arb": str(lm["lam_sym_arb"]),
            "r_sym_poly": str(lm["r_sym_poly"]),
            "r_sym_arb": str(lm["r_sym_arb"]),
        },
        "C1_C2_anchors": c12,
        "C3_large_t_envelope": c3,
        "C4_middle_t_exclusion": c4,
        "C5_small_t_regime": c5,
        "transition_crossover": tr,
        "total_elapsed_seconds": time.monotonic() - t0,
    }
    out_path = ROOT / "certificates" / "milestone-B-half-slice.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"ALL MILESTONE B / TASK 4.2 HALF-SLICE CERTIFICATES PASSED in {summary['total_elapsed_seconds']:.2f}s", flush=True)


if __name__ == "__main__":
    main()
