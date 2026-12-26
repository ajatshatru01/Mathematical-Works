# MAIS-O51 · v1.0-rc2 · 26 December 2026

**Global minimizers and the disappearance of superposition in a regularized two-feature ReLU model**

Utsav Ojha (@ajatshatru01), author and research lead. Candidate solution for independent review. OpenAI Codex assisted substantially with the mathematics, proof construction, code, certificates, partial formalization, internal review and manuscript.

## Changes since RC1

Theorem 2.2 and Section 10 distinguish the analytic steps from the sign certificate and the exact enumeration used to bound multiplicity. The revised tables separate four-sign codes, spell out the stronger feature and show degree products with their totals. Section 5.3 displays the derivative at equal magnitudes. The theorem statements, trial values and computational evidence are unchanged. Lean formalization remains partial and paused.

## Contents

- [Paper](MAIS-O51-v1.0-rc2.pdf) with the four main theorems in Section 2.
- [Technical supplement](MAIS-O51-supplement-v1.0-rc2.pdf) with proofs and the replay guide in Appendix F.
- [Preprint sources](MAIS-O51-source-v1.0-rc2.zip) with both TeX entry points, bibliography, compiled bibliographies, cross-references and five vector figures. Figure generator and checks are included.
- [Computational evidence](MAIS-O51-computation-v1.0-rc2.zip) with original programs, certificates, formal sources and replay records.
- [SHA-256 manifest](SHA256SUMS) for these four files and this guide. Verify it against a trusted copy from the pinned commit. On systems with sha256sum run sha256sum -c SHA256SUMS here. In PowerShell compare Get-FileHash -Algorithm SHA256 on each named file with the manifest.

## Read or rebuild

Extract both archives into the same empty directory, preserving their paths. They contain disjoint files. The computation archive alone suffices for the checks below. Use CPython 3.13.4 with the versions listed in requirements-m7.txt, assertions enabled. Run from the extraction root.

~~~sh
python -B -X utf8 manuscript/check_p13.py
python -B -X utf8 manuscript/replay_p13.py --run --workers 4
~~~

The first command checks the evidence inventory. The second runs 30 checks. See manuscript/P13.md for the scope of inherited exclusion proofs and further commands. The full Lean proof remains incomplete. The general decision procedure has no practical time bound.

The source ZIP can also be used alone. In its manuscript directory compile main.tex and supplement.tex with Tectonic 0.17.0, one at a time. Both use the supplied crossrefs.tex. The bibliography in this ZIP already embeds links. Regenerating the figures with python -B make_figures.py requires both archives, SymPy 1.14.0 and Matplotlib 3.10.3. The paper uses the shipped PDFs directly.

The evidence preserves historical file hashes. For the old Rennes link to Coste's notes use the [ICTP copy of Real Algebraic Sets](https://indico.ictp.it/event/a04204/session/10/contribution/7/material/0/0.pdf), Theorems 1.1 and 1.3 on PDF page 7. The current paper cites this copy.
