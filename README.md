# Domination polynomials of trees: gap nine and a new order bound

Every tree of domination gap nine has a unimodal domination polynomial; this is the first gap left open by Schaller [3]. For every gap g, a tree of order n with a nonunimodal domination polynomial satisfies n ≤ min(g² − g/2, 63g²/64). The bound is an explicit combination of Schaller's structural inequalities and holds for all gaps at once. For gap nine, Lean checks integer certificates for all 460 parameter triples at orders 40 through 77, and the enumerations of Schaller [3] and Imanov [4] cover the smaller orders.

Kangsu Kim (KΛRMA Research)  
ORCID 0009-0003-3133-8151  
KARMA082@proton.me  
Version 1.0.1 · 2026-12-30 · MIT

## Context

Alikhani and Peng [1] conjectured that the domination polynomial of every graph is unimodal. Counterexamples have been reported, among them bipartite graphs [5,6]. For trees, Beaton and Schoonhoven [2, Corollary 17] proved unimodality for g≤2, Hong [7] for all forests with g≤4, and Schaller [3] for g≤8. Heilman's unrefereed report [8] describes a proof for all trees with at least N0 vertices, where N0 is a computable constant far beyond the reach of enumeration. The bound proved here is explicit for every g.

After rounding down, the new bound is smaller than Schaller's at g=9 and at every g≥12. The two agree at g=11 (115), and at g=10 Schaller's bound 94 is the better one.

Imanov [4] enumerated all 205,683,441,527,953 trees with at most 39 vertices and reports that all of them have unimodal domination polynomials. We use this for orders 29 through 39. The general bound is a paper proof that uses no enumeration. The finite windows at gaps ten and above remain open here.

## Results and files

The paper proof combines rows (14) through (20) and (28) of [3]. Schaller's reduction supplies the link between trees and the integer systems. Theorem 1 gives an order bound of 76 at gap nine. Theorem 2 keeps order 77 so it does not depend on Theorem 1.

| Source under lean/TreeGap/ | Scope |
|---|---|
| Screen.lean | Integer criterion for orders 40 through 77 |
| Model.lean | Explicit matrix for each triple and depth |
| Integral.lean and Dual.lean | Integer Farkas inequalities |
| Main.lean | `exactly460`, `full` and `noSolution` |

Each line of `gap9.jsonl` gives the gap, order, domination number and index as a quadruple, followed by the depth, positive scale and sparse row multipliers. Omitted multipliers are zero. The checker tests polynomial inequalities and selected rows of the general argument, enumerates the gap-ten window and reconstructs all 422,056 column residuals. `orders.tsv` counts candidates by order, including earlier orders for context. `lean/index.tsv` relates the 460 certificates to their Lean modules.

## Reproduce

Read [the paper](MANUSCRIPT.pdf) or its [Markdown source](MANUSCRIPT.md). Unpack into a clean directory. From its root use Python 3.10 or later with the standard library. Run the checks before adding files. The first checks the complete manifest and exact integer computations. The second changes a mathematical input in memory and should exit with status 1. The third builds every module in a temporary directory using elan with Lean 4.37.1 installed.

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
python -I -B -X utf8 lean/build.py
```

Expected normal output includes `FloatOps=0 BAD=0 EXIT=0`. The core-only proofs use no axioms. The build has 135 modules and about 49 minutes of processor time. It prints dependency reports for the marked declarations.

## AI use

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

[1] S. Alikhani and Y.-H. Peng. Introduction to domination polynomial of a graph. Ars Combinatoria 114 (2014), 257-266. [arXiv:0905.2251](https://arxiv.org/abs/0905.2251).

[2] I. Beaton and S. Schoonhoven. On the unimodality of nearly well-dominated trees. [arXiv:2411.02288](https://arxiv.org/abs/2411.02288).

[3] M. Schaller. Unimodality of Domination Polynomials of Trees with Small Domination Gaps. [arXiv:2612.35698v1](https://arxiv.org/abs/2612.35698v1).

[4] Y. Imanov. Domination polynomials of all trees with at most 39 vertices, programs and complete results. Zenodo, [doi:10.5281/zenodo.24569605](https://doi.org/10.5281/zenodo.24569605).

[5] S. J. Silverman. Domination polynomials need not be unimodal. Zenodo, [doi:10.5281/zenodo.21587252](https://doi.org/10.5281/zenodo.21587252) (2026).

[6] Evidence Press. How many peaks can a bounded-degree domination polynomial have? Zenodo, [doi:10.5281/zenodo.24733204](https://doi.org/10.5281/zenodo.24733204) (2026).

[7] C. Hong. Unimodality of domination polynomials of forests with upper domination gap at most four. https://github.com/ARTHONG1/domination-polynomial-verification (2026).

[8] S. Heilman (contributor). Domination polynomials: finite counterexamples and eventual tree unimodality. [hexagon:2612.00651v1](https://hexagonmath.org/2612.00651v1) (2026).

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
