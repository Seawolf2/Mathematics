# Spectral minimax bounds for Nyström column selection

[Paper](minimax.pdf) · [LaTeX](minimax.tex) · [Short report](REPORT.md) · [Research record](RESEARCH.md) · [General proofs](lean/TR03.lean) · [Two-level proofs](lean/Nystrom.lean) · [TR-03 axioms](logs/axioms.txt) · [Two-level axioms](logs/nystrom-axioms.txt)

TR-03 asks how the worst-case gap between volume sampling and optimal Nyström column selection depends on the numbers of selected and omitted columns. The gap is taken over positive spectra, with the eigenvectors chosen adversarially for each spectrum. [TR-03 problem statement](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/TR-03/README.md) · [Open Problems in Numerical Linear Algebra repository](https://github.com/ajt60gaibb/OpenProblemsInNLA)

**TR-03 is partially resolved here.** Write $m=n-k$ and $C_0=2^{34}\exp(2560)$. For $k,m\ge2$ the written results give

$$\frac{3m(k+1)}{2mk+3m+\min(k,m)}
\le R_{n,k}\le\min\{k+1,m,C_0\sqrt{k},(6C_0+24)\sqrt m\}.$$

The right side improves the previous order when $m\to\infty$ and $k/m\to\infty$. The lower estimate tends to $3/2$ when both parameters diverge. There is no matching growth theorem.

For **all** positive spectra in dimension four,

$$R_{4,2}=\frac6{3+\sqrt5}.$$

The supremum is approached by $(1,1,t,t)$ as $t\to\infty$ and is never attained by a finite positive spectrum. This evaluates the supremum over spectra. An exact value of $x_2$ for every individual four-dimensional spectrum is still unknown here.

## Two-level spectra

Section 3 determines the maximum of the minimum two-column error for $(1,1,t,t)$ at every real $t>1$.

$$F(t)=\frac{3(t+1)+\sqrt{(t+1)(5t-3)}}{t+3},\qquad V(t)=\frac{6t(t+1)}{t^2+4t+1}.$$

The efficiency $\rho(t)=F(t)/V(t)$ decreases strictly from $1$ to $(3+\sqrt5)/6$. TR-03 uses its reciprocal. Equation (16) constructs an extremal matrix. All maximizers are related by signed permutations and have exactly five optimal choices. Corollary 3.4 gives the limiting inverse Frobenius norm problem. Section 4 proves that no arbitrary spectrum gives a larger supremum.

For $K=I+(t-1)P$ with $\operatorname{rank}P=r$, Sections 7 and 8 characterize equality and quantify the gap. Write $\kappa=\min(k,n-k)$ and $h=\min(r,n-r)$. Equality always holds when $\kappa=1$ or $h=1$. In all other cases equality holds exactly when $\kappa=2$ and a real equiangular tight frame of $n$ vectors in dimension $r$ exists. The criterion leaves the general existence problem for these frames open.

## Formal scope

The general formalization uses the parameter order `R k m` for $R_{k+m,k}$. Positive sequences on the natural numbers supply their first $k+m$ entries. Every positive finite spectrum extends to such a sequence. Orthogonality is $QQ^\top=I$. A choice orders both parts of a coordinate partition. Duplicating a subset with different orders leaves the minimum unchanged. The general benchmark `Y` uses sums of products over fixed-cardinality subsets.

| Checked declarations | Meaning |
| --- | --- |
| [Matrix](lean/Nystrom/Matrix.lean), [Schur](lean/Nystrom/Schur.lean), [Minors](lean/Nystrom/Minors.lean), [Bound](lean/Nystrom/Bound.lean) | The prescribed real orbit, Nyström product, inverses and projection reduction. The real Plücker relation gives the sharp universal bound for the two-level family. |
| [Witness](lean/Nystrom/Witness.lean), [Rigidity](lean/Nystrom/Rigidity.lean), [Symmetry](lean/Nystrom/Symmetry.lean) | Attainment, necessary and sufficient minor pattern, uniqueness up to signed permutations and five ties. |
| [Sampling](lean/Nystrom/Sampling.lean), [Analysis](lean/Nystrom/Analysis.lean), [Monotone](lean/Nystrom/Monotone.lean), [Nystrom](lean/Nystrom.lean) | The six weights and expected error, compact maximum, monotonicity and limits. The principal theorem `Nystrom.exact_result` assumes only $t>1$. |
| [Sharp](lean/TR03/Sharp.lean), [Four](lean/TR03/Four.lean) | `sharp42` proves the unrestricted supremum. `arbitrary` and `ratio_bound` prove a single rotation works for all six choices and give strict nonattainment. The limit uses the two-level library. |
| [Threshold](lean/TR03/Threshold.lean), [Certificates](lean/TR03/Certificates.lean), [Rotation](lean/TR03/Rotation.lean) | Exact sign certificates, strict perturbation and realization by an orthogonal matrix. |
| [General](lean/TR03/General.lean), [Normalize](lean/TR03/Normalize.lean) | Nyström product, Schur complement, positive definite orbit, compact maximum, elementary sums and normalization. |
| [Diagonal](lean/TR03/Diagonal.lean), [Finite](lean/TR03/Finite.lean), [One](lean/TR03/One.lean) | Constant diagonal by plane rotations. `bounded` proves the least upper bound property and $1\le R\le m$. `oneColumn` and `omit_one` prove the endpoint ratios. |
| [Energy](lean/TR03/Energy.lean), [Lift](lean/TR03/Lift.lean), [Iteration](lean/TR03/Iteration.lean) | Inverse-trace comparison, duplication, odd padding and the disjoint interval estimate. |
| [Counting](lean/TR03/Counting.lean), [Cut](lean/TR03/Cut.lean), [Spread](lean/TR03/Spread.lean), [Complement](lean/TR03/Complement.lean) | Log-concavity, deletion, inclusion bounds, spectral split and diagonal alternative. |
| [Reduction](lean/TR03/Reduction.lean) | `transfer_all` and `transfer_R` prove the all-spectrum implication for $k\ge3m$. The hypothesis `window m C` requires the fixed-spectrum bound $Y\le C\sqrt m X$ for every $3m\le l<7m$ in dimension $l+m$. |
| [Rank](lean/TR03/Rank.lean), [Exchange](lean/TR03/Exchange.lean) | `rankThree`, `linkBound` and `exchange` prove the exchange lemma for finite nonnegative weights with at least one positive basis and the factorization in equation (20). |

**Written arguments outside Lean** include the two-level expansion near $t=1$, Corollary 3.4, the equality and stability results of Sections 7 and 8, the arbitrary-dimensional equality of volume sampling expectation and `Y`, the $k+1$ bound, application of the exchange lemma to frame minors and its general spectral limit, and the Gaussian and Haar estimates. The paper verifies the required range of [Holden's estimate](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-further-2026-09-14/TR-03/manuscript.tex) in Appendix A. The general upper corollary uses that mathematical input. The Lean proof leaves it as an explicit premise. The special `R42` theorem uses the six-pair encoding of `Nystrom`. No Lean theorem identifies it with the general `R 2 2` encoding. No external numerical result is an assumption of the Lean proofs.

## Reproduction

Start at the Lake workspace root, one directory above this file. The [toolchain](../lean-toolchain) is Lean 4.37.0-rc1. [Lake](../lakefile.toml) uses [pinned packages](../lake-manifest.json) including Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` via TauCeti. A fresh machine needs elan, the pinned packages, Python 3.10 or newer, C++17 for the optional search, and latexmk with pdfLaTeX, amsart, lmodern, microtype, geometry, mathtools, amssymb, booktabs, xcolor and hyperref.

~~~sh
lake build
lake env lean Audit.lean
lake env lean spectral-minimax/lean/TR03.lean
lake env lean spectral-minimax/lean/Nystrom.lean
RUN_SEARCH=1 sh spectral-minimax/check.sh
~~~

Omit `RUN_SEARCH=1` to skip only the numerical search. The check script compares both axiom reports, regenerated certificates and exact calculations, and puts temporary outputs in `spectral-minimax/build/`. On a fresh dependency checkout the Mathlib cache can be obtained with `lake exe cache get`. The recorded builds reused installed dependencies. The [standalone build](logs/standalone-build.txt) compiled the two Nyström libraries from source in a fresh build tree. The [standalone audit](logs/standalone-audit.txt) checked 435 declarations across 32 modules. The [workspace build](logs/build.txt) and [audit](logs/audit.txt) include the separate tridisc library. Only `propext`, `Classical.choice` and `Quot.sound` are allowed by [Audit.lean](../Audit.lean).

The following individual commands run inside this project.

~~~sh
python3 code/discover.py
python3 code/verify.py
python3 code/gaps.py
python3 code/certify.py --check
python3 code/check.py
python3 code/exchange.py
mkdir -p build
c++ -std=c++17 -O3 -ffp-contract=off code/search.cpp -o build/search
build/search >build/search.csv
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build minimax.tex
python3 code/package.py
~~~

The last command creates `tr03-source.zip` with the LaTeX source, PDF, verification files and both Lean libraries in one Lake workspace. It excludes build caches and unrelated research.

- [Two-level discovery](code/discover.py) enumerates two integer grids of planes and brackets six crossings by rational bisection. The [log](logs/discovery.txt) separates observations from certified enclosures.
- [Direct verification](code/verify.py) checks the Nyström products, complementary inverse and weighted mean after a rationalizing diagonal similarity. See [seven exact examples](logs/exact.txt).
- [Dimension estimates](code/gaps.py) check the two-level inequalities on [1,140 parameter tuples](logs/gaps.txt).
- [Generator](code/certify.py) uses [integer polynomial expansions](code/poly.py). Without `--check` it rewrites the generated Lean file. Every polynomial identity is checked by Lean.
- [Rotation checks](code/check.py) include an inward rational approximation to $p_0$ on an integer grid and a separate floating-point stress test. See [results](logs/check.txt).
- [Exchange checks](code/exchange.py) compute exact determinant ratios and inverse costs and test doubling with rational arithmetic. See [results](logs/exchange.txt).
- [Numerical search](code/search.cpp) evaluates every complementary set in each trial. [Recorded CSV](logs/search.csv) contains 245 cases. Floating-point scores and final digits may differ across platforms. [Research record](RESEARCH.md) gives the seeds, tolerances and interpretation.
- [Reproduction log](logs/reproduce.txt) covers both libraries, the mathematical checks and the single paper.

This is an AI-assisted research draft. No external submission has been made.
