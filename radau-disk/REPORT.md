# Proposed update for OpenProblemsInNLA IE-27

**Recommended status remains Partially resolved.** Draft prepared 18 December 2026. No external submission or peer review has taken place.

[Manuscript](radau.pdf) · [Editable paper](radau.tex) · [Reproduction guide](README.md) · [Interval output](logs/interval.txt) · [Lean axiom report](logs/axioms.txt)

## Proposed catalogue text

For the increasing Radau IIA order, exact unit-upper Crout factorization and real positive shifts, the accompanying computer-assisted proof establishes

$$
0<r_q=\|U_q-I\|_2<1,\qquad
\|(I+\mu L_q^{-1})^{-1}(U_q-I)\|_2<r_q
$$

for all $\mu>0$ at $q=2,\ldots,160,192,224,256$. These 162 counts include the 66 cases of the [September update](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-ie-extensions-2026-09-13/manuscripts/IE-27/report.pdf) and 96 additional counts. A polynomial matrix witness certifies the strict square-root inequality using Arb enclosures, including at the exact singular Gram matrix. The spatial conclusion follows for SPD mass and stiffness matrices.

For every stage count, let $N=U-I$, $B=L^{-1}$ and $r=\|N\|_2$. Any violation must lie in

$$
\left(\sum_{k=0}^{q-1}\frac{\|N^kB\|_2}{r^k}\right)^{-1}
<\mu<\|L\|_2+\|LN\|_2/r .
$$

The factor $-N$ is diagonally similar to a positive transition matrix above the diagonal with zero final row. From this structure the manuscript derives $\|N^m\|_2\ge1-Cm/\sqrt q$. Consequently $r_q$ approaches one along any unbounded admissible sequence. The spectral radius at nonzero shifts need not approximate this norm. A separate symmetric product criterion reduces the exact closed-disk problem at each stage count to nonnegativity of univariate real polynomials.

## Verification boundary

Lean 4 checks the Legendre differential identities and the elimination sign and sum result given the ordered factorization of the node polynomial and the scaled matrix equations. It checks a drift estimate, test-function inequality, two endpoint estimates, a finite-list coefficient test and the operator certificate implication. The node existence, collocation, spatial reduction, bulk estimates and interval computations are outside Lean. The [module-by-module audit](README.md#formal-scope-and-dependencies) gives the explicit assumptions.

The universal conjecture remains unsettled for intermediate shifts at admissible $q\ge161$ other than 192, 224 and 256. Neither admissibility nor the sufficient square-root test has been proved for every $q$. No counterexample satisfying the original hypotheses is claimed.

The results and code were developed with substantial OpenAI Codex assistance. The archive and audit logs should accompany any proposal for independent review.
