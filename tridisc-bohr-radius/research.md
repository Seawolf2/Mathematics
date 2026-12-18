# Research and verification notes

17 December 2026

## What changed the approach

* [Boas and Khavinson](https://arxiv.org/abs/math/9606203) posed the exact finite-dimensional question. [Bayart, Pellegrino and Seoane-Sepúlveda](https://arxiv.org/abs/1310.2834) use a polynomial formulation for the asymptotic problem. Polynomial density suggests an upper approximation. It does not quantify the other direction near a unimodular constant.
* [Knese](https://arxiv.org/abs/2410.21693) explains the distinction between scalar and operator contractivity. [Allu, Manna and Pal](https://arxiv.org/abs/2612.13534) study Bohr–Agler radii. Operator realizations are useful to construct examples. Assuming such a realization for an arbitrary tridisc Schur function would change the problem.
* The [bidisc register](https://teorth.github.io/optimizationproblems/constants/59a.html) distinguishes submitted records from refereed results. The [Jac0xb upper certificate](https://github.com/Jac0xb/c59a-bidisc-bohr-lean) and [Agler lower certificate](https://github.com/math-optimization-problems/c59a-bidisc-bohr) provide examples of formal bounds. The [AI bidisc manuscript](https://github.com/jiuxun9x/exact-value-of-the-bohr-radius-of-the-bidisc) proposes an exact two-state formula. None of these external results is a lemma in the Lean proof.
* Our independent check of the AI manuscript used the positive-real matrix identity and direct quotient division with a common denominator depending only on degree. It reproduced a strict violation at the advertised radius with 1,431 terms. We did not verify its global endpoint certificate. Literature coverage is a dated search, not a priority determination.

## Construction

Direct truncation at sup norm one has a scaling problem. A fixed additive error may swamp the nonconstant budget when the constant term approaches one. Divide the nonconstant terms by the available budget first. With a one-sided real-part constraint, a uniform coefficient bound of two follows by integration against a nonnegative density. A failed one-sided test can be converted back by an affine map with explicit step size. This avoids having to track coefficient errors in a Möbius transformation.

A finite lattice of evaluations alone can give a spurious maximum between nodes. Bounding the variation by telescoping each monomial yields a padding of 1/n. A second lattice, for coefficients, uses the same mesh. Rounding the absolute values down makes the objective rational. The error is bounded even for tables that are very far from optimal. Radial dilation before truncation leaves a geometric product tail. The positive minimum degree turns the additive losses into a radius correction.

The proof gives a single sequence of finite rational functions of the input radius (piecewise polynomials) and a limit with a unique crossing. Neither monotonicity in the level nor an exact optimizer on an infinite-dimensional space is assumed. The price is exhaustive enumeration. The first nontrivial level already has roughly 1.85 million choices for each of seven free coefficients before the evaluation grid is considered.

## Numerical investigation

[search.py](code/search.py) uses repeated multiplication by a diagonal monomial matrix followed by a fixed unitary. Homogeneous layers are separate arrays. The free search uses eleven real parameters, six seeded starts and degree-ten objectives. It re-evaluates at degree 24. The symmetric search goes through degree 32. The best free run approached the balanced vector, which motivated the candidate symmetric model. Local searches cannot exclude other unitaries, larger state spaces or scalar functions outside the realization class.

The fixed data in [certificate.json](code/certificate.json) use the last symmetric parameter rounded to seven places, the crossing radius rounded upward at 15 places, and two more degrees than the search. [verify.py](code/verify.py) constructs integer matrices, checks unitarity after clearing denominators, propagates each coefficient with Gaussian integers and rounds the modulus down before weighting. The three negative controls change the degree, evaluation radius and model parameter separately. The resulting upper bound is a property of an explicit example. The conjectured optimality of the symmetric family is open here.

The lower estimate in [comparisons.py](code/comparisons.py) combines the three pure powers into a single contribution by taking a root-of-unity average with selected phases. The integer square roots round up and the discarded tail is bounded analytically. See Section 6 for the proofs and exact scalings.

## Verification boundary

The [principal theorem](lean/TridiscBohr/Exact.lean) is independent of every numerical run. The supplementary decimal interval and the fixed-dimension generalization are proved on paper, with the decimal arithmetic checked separately. The standalone build uses the same Lean sources and pins as the workspace. No external mathematical package beyond Mathlib is imported by the development.
