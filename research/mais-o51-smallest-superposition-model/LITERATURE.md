# Literature review

## Additional primary source checked for the algebraic reduction (2026-11-27)

Michel Coste, *An Introduction to Semialgebraic Geometry*, October 2002, Theorem 4.8, p. 66, semialgebraic Sard theorem. Primary PDF: https://arxiv.org/pdf/2611.31550 (v1, accessed live). Search: `Michel Coste introduction semialgebraic geometry connected components semialgebraic path pdf`. The author-hosted PDF at https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf timed out; the arXiv PDF was read successfully. Imported result: smooth semialgebraic maps have a lower-dimensional semialgebraic critical-value set. New deduction, with hypotheses checked in `results/exhaustive-algebraic-reduction.md`: each rational chamber extension has finitely many real critical loss values. This source does not supply a solution of MAIS-O51 and establishes no novelty claim for the new work.

## Search log

| Date | Service | Query | Outcome |
|---|---|---|---|
| 2026-11-27 | Primary source (prior note) | `https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md` | Transcribed verbatim in `results/partial-solution.md` ("The regularized phase diagram of the smallest model", status: open). |
| 2026-11-27 | `search_web` | `"MAIS-O51" OR "The regularized phase diagram of the smallest model" Math-for-AI-Safety MAIS` | Grounding summary returned MAIS agenda overview; summary mixed labels `MAIS-O41` and `MAIS-O51`. |
| 2026-11-27 | `search_web` | `"MAIS-A4" "Math-for-AI-Safety" superposition OR "Toy Models of Superposition"` | Confirmed MAIS-A4 is the Superposition agenda inspired by Elhage et al. (2022) and Levine's survey. |
| 2026-11-27 | `search_web` | `"MAIS-O51" "superposition" OR "ReLU" OR "Toy Models" OR "smallest model"` | Confirmed `MAIS-O51` is "The regularized phase diagram of the smallest model" (two features in one dimension) under agenda `MAIS-A4`. |
| 2026-11-27 | `search_web` | `"Math for AI Safety: An Invitation for Mathematicians" "Example 6.1" OR "superposition" OR "smallest model"` | Confirmed connection to Levine's survey and MAIS-A4 Example 6.1; exact equations of Example 6.1 not retrieved verbatim via search summary. |
| 2026-11-27 | `search_web` | `"Toy Models of Superposition" "Two Features in One Dimension" exact formula phase transition equation` | Secondary summaries of Elhage et al. (2022) 2-feature 1D toy model (unregularized, antipodal vs dedicated). |

## Sources

1. **MAIS-O51**: Math for AI Safety (MAIS) Open Problem O51, *The regularized phase diagram of the smallest model*, `https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md` (accessed 2026-11-27 via `results/partial-solution.md`). Status: open. Defines the exact regularized objective $L_{S,I,\lambda}$ with penalty $2\lambda w_1^2 w_2^2$.
2. **Elhage et al. (2022)**: N. Elhage, T. Hume, C. Olsson, N. Schiefer, T. Henighan, S. Kravec, Z. Hatfield-Dodds, R. Lasenby, D. Drain, C. Chen, R. Grosse, S. McCandlish, J. Kaplan, D. Amodei, M. Wattenberg, C. Olah, *Toy Models of Superposition*, Transformer Circuits Thread (2022). Introduces the 2-feature 1-dimension toy model and empirical/analytical unregularized phase changes (unreviewed at full theorem/formula level here; secondary search summaries only).
3. **Levine / MAIS-A4**: L. Levine, *Math for AI Safety: An Invitation for Mathematicians* (arXiv) and MAIS Agenda `MAIS-A4` (Example 6.1). Primary full text not yet independently checked.

## Prior-art boundary

- Exact unregularized ($\lambda = 0$) 2-feature 1D models are discussed in Elhage et al. (2022) and MAIS-A4 Example 6.1, though exact theorem statements from those texts have not been independently audited verbatim here.
- No published closed-form solution for the regularized ($\lambda > 0$) global minimizer phase diagram of `MAIS-O51` was found in the searches above; however, search was limited to web search summaries, so full literature novelty cannot be asserted from this bounded search.
