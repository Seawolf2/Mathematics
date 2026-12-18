# TR-03 submission draft

**Proposed status is partial progress.** The sharp joint order remains open. See the [paper](minimax.pdf), [Lean theorem statements](logs/axioms.txt) and [reproduction instructions](README.md).

Let $m=n-k$ and $C_0=2^{34}\exp(2560)$. Use the [original definition](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/TR-03/README.md) with a real eigenbasis chosen before the minimizing subset.

## Complementary dimension

For every positive spectrum, the following deterministic implication holds. Suppose $y_l\le C\sqrt m\,x_l$ for all spectra of lengths $l+m$ with $3m\le l<7m$. Then for $k\ge3m$ there exists one $Q$ such that **every** size-$k$ subset has error at least $y_k/((2C+24)\sqrt m)$. Applying [Holden's Theorem 1.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/TR-03/manuscript.tex) gives

$$R_{n,k}\le\min\{k+1,m,C_0\sqrt k,(6C_0+24)\sqrt m\}.$$

Normalize the precision eigenvalues by $\mu_i=(e_{k+1}/e_k)/\lambda_i$ and sort in descending order. Then $e_m(\mu)=e_{m-1}(\mu)$. Use the Schur identity to maximize the minimum trace of an inverse $m$-block. When doubling a prefix of length $N$, split each coordinate into two copies and use the new eigenvalues on the differences. A chosen pair of copies gives a low Rayleigh quotient. For distinct copies, the largest reciprocal cost $z$ becomes at most $z/2+\mu_N$ with zero-based indexing. The increments to $(n+1)z$ are controlled by disjoint intervals of the precision spectrum. The bound $\sum\mu_i/(1+\mu_i)\le m$ gives either a small total increment or a direct diagonal construction. No condition number bound or boundary approximation is needed.

## Four dimensions and a lower estimate

For all positive spectra of length four, $y_2/x_2<6/(3+\sqrt5)$. The supremum is that constant by the two-level sequence $(1,1,t,t)$ as $t\to\infty$. The upper proof mixes two precision eigenvectors between two pairs of coordinates. A single scalar parameter controls all six errors. The positivity certificate works with all four ordered eigenvalues. The two-level calculation was already credited in the September manuscript.

For $m,k\ge2$ an independent exchange argument gives

$$R_{n,k}\ge\frac{3m(k+1)}{2mk+3m+\min(m,k)}.$$

Fixing $m-2$ rows in a squared maximal minor gives a zero-diagonal matrix of rank at most three indexed by the possible remaining rows. Summing its spectral inequality over the fixed rows gives a basis with controlled inverse Frobenius norm in every frame. This is a constant gap. The earlier report mentions prior constant gaps, and we make no priority claim for that phenomenon.

## Formal scope and disclosure

Lean proves the unrestricted four-dimensional supremum and nonattainment, the deterministic transfer with its displayed hypothesis, $1\le R_{n,k}\le m$, both endpoint ratios and the exchange inequality for abstract weights satisfying the two-row determinant identity. The probabilistic estimate, application to frames, and general lower-bound limit have written proofs. No machine-checked sharp joint order is claimed. The project used AI assistance and has not had independent human peer review.
