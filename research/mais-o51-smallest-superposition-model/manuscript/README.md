# MAIS-O51 · v1.0-rc2

**Global minimizers and the disappearance of superposition in a regularized two-feature ReLU model**

Utsav Ojha ([@ajatshatru01](https://github.com/ajatshatru01)), author and research lead · 26 December 2026

[Paper](release-v1.0-rc2/MAIS-O51-v1.0-rc2.pdf) · [Technical supplement](release-v1.0-rc2/MAIS-O51-supplement-v1.0-rc2.pdf) · [Download and verification guide](release-v1.0-rc2/README.md) · [Computational replay](P13.md)

This candidate solution treats independent sparse uniform inputs, positive relative importance and positive interference penalty. [Theorems 2.1–2.4](sections/model.tex) give attainment and the best axes, recovery and a uniform count of all minimizers, the critical penalty, and the exact semialgebraic phase diagram. Section 6 distinguishes opposite signs from the literal equal-length condition in [MAIS-O51](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md). At a positive cutoff shared configurations may still tie with axes.

The [master theorem](../results/milestone-8-10-master-theorem.md) and [claim map](p1-claims.md) identify the mathematical evidence. [Lean coverage](../formal/README.md) is partial. No end-to-end formal verification, independent review, priority or practical runtime guarantee is claimed.

## Revision notes

RC2 identifies the computer-assisted parts of Theorem 2.2, expands the derivative in Section 5.3 and improves table legibility. The mathematical statements and archived computational evidence are unchanged. The [release manifest](release-v1.0-rc2/SHA256SUMS) covers both volumes, the TeX source archive, computational evidence and the reviewer guide.

## Build and check

From this directory, with Python and Tectonic 0.17.0, run the following. On first use add --fetch to the build command if downloading TeX resources is appropriate. The default build is offline. Both entry points use generated cross-volume references. For direct TeX compilation use the prepared source ZIP in the release directory.

~~~sh
python -B build.py
python -B check_p12.py
python -B check_p15.py
~~~

The figure and PDF checks use Matplotlib 3.10.3, SymPy 1.14.0 and PyMuPDF 1.27.1. To regenerate the vector figures run python -B make_figures.py before the build. The bundled figures suffice for compilation. The [bibliography](references.bib) holds the original records. The build attaches source links to the staged bibliography.

From the parent problem directory with [pinned dependencies](../requirements-m7.txt), run the inventory and optional full 30-job replay.

~~~sh
python -B -X utf8 manuscript/check_p13.py
python -B -X utf8 manuscript/replay_p13.py --run --workers 4
~~~

The replay omits many historical covers. Appendix F records which results are inherited and how to rerun them. The internal editorial review preceded release numbering. The release manifest identifies the numbered PDFs.

## Contributions

Utsav Ojha selected the problem, directed the research, set verification goals and oversaw development. OpenAI Codex contributed substantially to mathematical reasoning and proof construction, computations, certificate generation and checking, partial Lean formalization, adversarial review and writing. The internal review shared software and AI assistance with development. The two other candidate solutions cited in Section 1 identify overlapping work. Neither supplies a proof dependency.
