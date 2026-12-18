# Formal scope and dependency audit

The build uses [Lean 4.37.0-rc1](../lean-toolchain), commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The workspace [Lake manifest](../lake-manifest.json) locks Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` through TauCeti `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. The PF01 library imports Mathlib directly. No TauCeti theorem or other Mathematics project is imported by PF01.

## Statements

In [Basic](lean/PF01/Basic.lean) a slice is a subtype of finsets of `Fin n` of the specified cardinality. Ground labels run from zero to n−1. The matrix `meet n k l` is the real cardinality of the intersection of a k-set with an l-set. The problem uses k = n/2 with natural division and l = n−k. `Feasible` requires a positive natural size and two families of real square matrices satisfying Mathlib positivity and all trace equations. `psdRank` is the least such size if one exists and zero otherwise. `feasible_meet` supplies a diagonal construction for n positive. No claim uses the fallback.

| Source | Checked content |
|---|---|
| [Basic](lean/PF01/Basic.lean) | Incidence spanning, ordinary rank n when both subset sizes lie strictly between 0 and n, submatrix monotonicity with a feasible parent, adjacent monotonicity, zero-trace orthogonality, rank sum, congruence by mutually inverse real matrices. |
| [Dimension](lean/PF01/Dimension.lean) | For finite-index matrices with real PSD factors of size r, both span dimensions are at least ordinary rank and their sum is at most ordinary rank plus r(r+1)/2. |
| [Spectral](lean/PF01/Spectral.lean) | In real size four, symmetric matrices annihilating a nonzero symmetric matrix span at most six dimensions. For an indefinite matrix the bound is three, and its symmetric anticommutant has dimension at most four. The finite enumeration uses kernel reduction. |
| [Slice](lean/PF01/Slice.lean) | For maps from real eight-space into a finite-dimensional real vector space annihilating the ones vector, pointwise proportionality on four-sets implies proportionality if the reference map has rank at least four. |
| [Reduce](lean/PF01/Reduce.lean), [Normal](lean/PF01/Normal.lean) | A putative size-four realization at nine yields an eight-coordinate model with a linear side and at most one extra direction on the other side. The model admits congruence normalization. |
| [Projection](lean/PF01/Projection.lean), [Bound](lean/PF01/Bound.lean) | Every normalized such model forces projections. No such model exists. At eight the span pairs are restricted to (8,10), (9,9), (10,8). At nine size four is impossible and rank is at least five, hence the latter bound holds at every larger order. |
| [Graph](lean/PF01/Graph.lean), [Sphere](lean/PF01/Sphere.lean) | Explicit scaled graph products. For n≥3 and 0<k<n, size a+b works if ab≥n−2 for the k versus n−k problem. The minimum-over-packing simplification to the ceiling is in the paper. |
| [Results](lean/PF01/Results.lean) | Unconditional intervals 4 ≤ r(7) ≤ r(8) ≤ 5 and 5 ≤ r(9) ≤ 6. |

## Trust and reproduction

[PF01.lean](lean/PF01.lean) prints the dependencies of the principal statements. [Check.lean](lean/Check.lean) restates the main results directly with `meet 9 4 5`, `meet 7 3 4` and `meet 8 4 4`, and checks every declaration in each imported PF01 module with Lean's `collectAxioms`. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. No problem-specific axioms, placeholders, native decision tactics or external solver calls enter the proofs.

The local audit checked 263 declarations in 12 PF01 modules. The [workspace audit](../Audit.lean) also covers the other libraries. The separate Lean kernel replay used `lake env leanchecker -v PF01`.

[Build](logs/build.txt) · [Axiom lists](logs/axioms.txt) · [Local audit](logs/local-audit.txt) · [Workspace audit](logs/audit.txt) · [Replay](logs/kernel.txt) · [Full check](logs/check.txt)

## Boundary

The formal result at seven is the interval only. There is no verified exact rank at seven, eight or nine. The stronger rank-three version of the proportionality lemma, the order-seven span exclusions, projective counts, the triangular-number generalizations and the attainment proof are written arguments. Earlier exact ranks at five and six are credited to Colbrook. The Lean graph proof uses a different isometry from the integer JSON data. The finite JSON arithmetic and historical diagnostics were checked separately, and no JSON or numerical result is trusted by Lean.
