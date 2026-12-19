# Proposed RE-03 status update

**Recommended classification: partial progress, pending review.** This is a draft for the maintainers. It has not been submitted.

[Recursive refreshing and two-sided estimation for HODLR approximation](hodlr.pdf) addresses [the original RE-03 model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RE-03/README.md). For $n=2^L k$, $L\ge 2$, $k\ge 1$ and $0<\varepsilon<1/2$, the proposed new nonadaptive bound is

$$q_{\rm na}\le C\min\{n,kL\log(2L)+kL/\varepsilon+k/\varepsilon^2\}.$$

The algorithm uses exact products on both sides and arbitrary measurable decoding. Its mathematical output is proper, and the fixed-input failure probability is at most 0.01. The proof handles zero optimum separately. The proposed upper bound improves both depth-dependent terms in [Holden's continuation](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/submission/manuscript/re03_extended_results.pdf). The original lower order is retained with credit to Holden. The paper gives an alternative derivation using independent Gaussian entries for both hard families and a bound on the gain from fitting the noise in unreserved columns.

Combining the bounds gives the proposed order

$$\Theta\big(\min\{n,kL/\varepsilon+k/\varepsilon^2\}\big)$$

for both adaptive and nonadaptive query budgets whenever $\varepsilon\log(2L)\le1$. In particular this covers the transition near $1/L$ and the accuracy-dominated regime. Along unbounded depths, $q_*=\Theta(n)$ precisely for $\varepsilon=O(2^{-L/2})$. A factor of order at most $\log(2L)$ remains at constant accuracy. The unrestricted joint rate, even at fixed rank and constant accuracy, and the possibility of an adaptivity separation there remain open.

## Suggested review priorities

1. The two-strip estimate stacks operator errors from orthogonal row or column groups using independent second batches. Its constants should not depend on ambient dimension.
2. The pilot colors terminal nodes of each interval independently. Off-color restrictions must remove every unprocessed diagonal square while leaving only known-subtraction error on earlier levels.
3. The leading covariance trace is bounded by integrating capped child masses. Full trace has an extra logarithm. The proof uses the full trace as a decreasing potential only.
4. Each fresh batch tests an entire distribution of splits by averaging the positive spectral discrepancies. The argument requires neither a union bound over the grid nor an independent batch per library member.
5. The final quadratic estimator uses fresh probes, and the estimate of its leading singular energies uses a Gaussian decoupling argument. Projection within a near-tie core and the cost of skipping larger cores both need checking.

[Lean verification scope](FORMAL.md) · [source review](SOURCES.md) · [reproduction](README.md) · [research log](RESEARCH.md). The new asymptotic result is a written proof awaiting independent review. The full-grid decoder is computationally enormous. Reduced experiments are illustrative and have substantial failures. Neither the code nor the Lean library certifies the new randomized query bound.
