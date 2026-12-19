# Proposed SP-03 update for OpenProblemsInNLA

**Proposed status — solution claimed for the displayed conjecture, pending review.** The general problem of finding a simple closed formula remains open. This document has not been sent to the repository.

The attached [manuscript](symplectic.pdf) proposes $D_4=31\,392$, contradicting $2^{16}+2^7=65\,664$. It uses the ordinary bilinear Frobenius form and the standard symplectic group throughout. The first three degrees are recovered as 4, 24 and 544. Historical priority and independent peer review are not claimed.

## Mathematical claim

Write $S_{m,r}$ for the rank $r$ matrices with both row and column spaces isotropic for the alternating form, and $Q$ for the fixed Frobenius isotropic quadric. For every positive $m$ the proposed degree identity is

$$
 D_m = 2^m +(-1)^{m-1}
 \chi_c(\mathbb P S_{m,m}\setminus(Q\cup H))
$$

for a general hyperplane $H$. The proof first specializes the family $s\,\mathrm{Sp}_{2m}$, keeping the data independent. A radial tangent approximation in the valuation ring and differentiation in the data exclude poles. At a rank $r$ point a local product chart leaves $s\,\mathrm{Sp}_{2(m-r)}$ transverse to the stratum. Its limiting linear functional produces $2^{m-r}$ simple lifts. The Euler obstruction formula for projective Euclidean distance degree then gives a binomial cancellation. These arguments establish completeness in the written proof.

## Computation

Two evaluators of the intersection formula in Section 6 give the rank-four bundle characteristics $8,-280,1056,-3984$. Inverting the extension multiplicities gives $C_{4,4}=-31376$. The primary code works modulo three primes of product greater than $2^{64}$, an upper bound from the original 64 quadrics. It reduces rational fixed-point summands with invertible denominators. A second implementation uses a fourth prime and a different chart construction. Theorem 6.2 gives a finite combinatorial expression in every rank, with [rational reference code](code/general.py). Its inverse coefficients have exponential series in the squared factorial basis given by $1/(\sum_{j\ge0}4^jt^j/(j!)^2)$.

The separate [root replay](logs/roots.txt) checked all 31,183 supplied rank-four centers from [Holden’s September continuation](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-sp-continuations-2026-09-14/SP-03/submitted). New parameter loops and [three additional certificates](certificates/extra.npz) give **$D_4\ge31\,186$** by persistence, independently of the intersection argument.

## Review requested

1. Check the valuation proof, especially the differentiation of algebraic coefficient functions and the simultaneous genericity of the transverse data.
2. Check the logarithmic conormal line on the compactified graph, the Gysin factor for the radical, and the degeneration of the blockwise diagonal graph.
3. Compare the first construction with [flags.py](code/flags.py) and the joint blowup in Proposition 6.1 with [joint.py](code/joint.py). Check in particular the pushforward to the smooth comparison fans in Section 6.3. The [rational checks](code/check_flags.py) test each construction on one plane at a time.
4. Reproduce the [primary](logs/degree.txt) and [secondary](logs/direct.txt) finite sums using the [instructions](README.md).

The [Lean library](lean/SP03.lean) proves the equation reductions, split transverse count, a conditional differential-field no-pole theorem, all-rank sum inversion, the simple-root lower-bound implication and conditional modular recovery. Its [axiom audit](logs/axioms.txt) passes. The proposed generic count has **no end-to-end Lean proof**. The geometric and numerical portions are distinguished in the manuscript and the README.

GPT-6 through OpenAI Codex developed the argument and software and prepared this draft. Prior reductions and the initial data are due to Sidney Holden. No publication or submission is implied.
