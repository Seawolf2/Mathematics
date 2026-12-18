# Positive transport in the Radau IIA stage factorization

**IE-27 remains partially resolved.** This project concerns the [real-positive-shift SPD formulation](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-27/README.md). There is no universal proof or counterexample here.

[Paper](radau.pdf) · [LaTeX](radau.tex) · [Proposed repository report](REPORT.md) · [Research log](RESEARCH.md) · [Lean entry point](lean/IE27.lean) · [Arithmetic checks](logs/interval.txt)

## Results

Write $A^{-1}=LU$ with unit upper factor, $B=L^{-1}$, $N=U-I$, $r=\|N\|_2$ and $T(\mu)=(I+\mu B)^{-1}N$. The order of the Radau nodes is increasing.

* Diagonal similarity transforms $-N$ into a strictly upper matrix $P$ with positive entries above the diagonal, row sums one on nonfinal rows and a zero final row. The proof uses mixed interpolation and Rolle's theorem.
* For all stages and integers $m\ge1$, $\|N^m\|_2\ge 1-Cm/\sqrt q$ with an absolute constant. In particular $r\to1$ on any unbounded admissible subsequence. This lower bound on the proposed radius gives no spectral lower bound for $T$. See Theorem 1.1 for the conventional proof.
* Every violation is confined to the open interval in Proposition 5.1, which keeps $B$ and $L$ inside norms of products. Corollary 5.2 shows that both endpoints strictly improve the earlier estimates at every stage. Theorem 5.3 characterizes the exact closed disk by nonnegativity of univariate polynomials and handles equality.
* For **2 through 160, 192, 224 and 256** the interval verifier proves $0<r<1$ and $\|T(\mu)\|_2<r$ simultaneously for every real $\mu>0$. This is 162 stages, including all 66 in the September 2026 reports. The proof verifies the square-root condition using a polynomial matrix witness. It uses no sampling of shifts.

The intermediate shifts at other admissible stages, unconditional admissibility and the all-stage square-root inequality remain open. The results concern symmetric positive definite spatial pairs. Complex shifts and nonsymmetric pairs are outside the claim.

## Reproduction

Use the workspace root, the directory containing `lakefile.toml`. The standalone source archive uses the same relative paths. Lean **4.37.0-rc1** is pinned in `lean-toolchain`. The root `lake-manifest.json` locks Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` through TauCeti `e0e414ce57522ba17560057ad0d7f2edab91bf0c`. The IE27 modules import Mathlib directly. Keep the lockfile. On a new checkout, install elan and retrieve the library cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v IE27
lake env lean radau-disk/lean/IE27.lean
```

The [workspace build](logs/build.txt), [workspace audit](logs/audit.txt), [standalone build](logs/standalone-build.txt), [standalone audit](logs/standalone-audit.txt), [replay](logs/recheck.txt) and [principal axioms](logs/axioms.txt) are recorded. The independent package archive has an IE27-only configuration and audit. The workspace audit checks every declaration in each project library. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

The arithmetic and searches were run on arm64 macOS with Python 3.15.2 and FLINT 3.6.0. Use [the locked Python packages](requirements.txt) and a TeX installation with `latexmk`, pdfLaTeX, AMS, Latin Modern, microtype and booktabs. For reproducibility use one BLAS thread.

```sh
python3 -m venv radau-disk/build/env
. radau-disk/build/env/bin/activate
python3 -m pip install -r radau-disk/requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
sh radau-disk/check.sh
# Include the floating-point searches as well
RUN_SEARCH=1 sh radau-disk/check.sh
```

The full arithmetic run can take several minutes. The workflow in `.github/workflows/ie27.yml` runs the formal, interval, symbolic and paper checks. Rebuild the standalone archive from the shared workspace with `python3 radau-disk/code/package.py`. It retains the Lean lockfile and omits cached dependencies.

## Formal scope and dependencies

| Lean module | Checked statement | Inputs still required for application |
| --- | --- | --- |
| [Rows](lean/IE27/Rows.lean) | A mixed set of values and derivative zeros fixes the signs of the remaining derivative ratios. | Strictly ordered distinct nodes, degree bound and pivot normalization. |
| [Elimination](lean/IE27/Elimination.lean) | `stochasticRows` derives the signs and zero row sums of the unit upper factor of the dual differentiation array on nonfinal rows. | Lower elimination and unit upper equations. |
| [Radau](lean/IE27/Radau.lean), [Legendre](lean/IE27/Legendre.lean) | `coupled`, `legendreEquilibrium` and `legendreRows` prove the shifted Legendre differential identities, identify the dual entries and obtain the row assertion. | A nonzero scalar times the product of the supplied linear factors equals the shifted Legendre difference. The nodes are positive, strictly ordered and below one before the last. Nonfinal scaled inverse entries have the stated Cauchy form. A lower matrix times this inverse equals the unit upper factor. |
| [Transport](lean/IE27/Transport.lean) | `transport` and `powerCorrelation` prove the all-power drift and weighted test bounds. | Nonnegative kernel, balance, monotonicity and explicit test-function inequalities. The bulk estimates and conversion to Theorem 1.1 are written proofs. |
| [Windows](lean/IE27/Windows.lean) | `smallWindow` and `largeWindow` exclude both endpoints in a complex normed space. | The normalized eigenvector identities, nonzero vector and products, $|u|<1$, positive shift, and nilpotence in the first bound. |
| [Obstruction](lean/IE27/Obstruction.lean) | `diskPoly_iff` checks the closed disk exactly for a finite list using all ordered conjugate products. | The list is supplied. The symmetric product compression and elimination of the shift in the paper are separate. |
| [Certificate](lean/IE27/Certificate.lean) | `minorant`, `rootCheck`, `gramRay`, `normRay`, `spectralRay` verify the polynomial certificate and the non-strict Euclidean spectral conclusion. | Normalized upper norm at most one, two matrix inequalities and a left inverse of the shifted factor. The square-root statement uses a positive minorant. |

The Lean development does not establish existence of the roots, construct the Butcher integral and its inverse, prove the pivot and spatial reductions, formalize the bulk analysis or replay the Arb calculations in the kernel. The conventional paper proves these applications with the stated finite coverage. No polynomial coefficient sign or matrix witness is assumed uniformly in $q$.

## Computations

Run these commands from `radau-disk/` with the environment active.

```sh
python3 code/exact.py
python3 code/verify.py 65
python3 code/verify.py $(seq 2 160) 192 224 256
python3 code/certificates.py 3 65 79 128 160 256
python3 code/search.py 2 3 4 8 16 32 64 $(seq 65 79) 96 128 160 192 256 384 512
python3 code/precision.py
python3 code/structure.py
python3 code/windows.py
latexmk -pdf -halt-on-error -outdir=build radau.tex
```

* [Exact low-stage checks](code/exact.py) integrate the cardinal polynomials and verify the symmetric product coefficients in $\mathbb Q(\sqrt6)$ by rational comparisons. See [output](logs/exact.txt).
* [Verification](code/verify.py) reconstructs nodes, Crout factors and the squared norm by certified enclosures. It generates a dyadic matrix on demand, then checks strict Gram inequalities. All proof decisions depend on Arb enclosures. NumPy and SciPy supply candidate numbers only. A failed check is inconclusive. Keep assertions enabled.
* [Stored witnesses](certificates/) are binary64 arrays $Z$ interpreted as dyadic data. [Replay](code/certificates.py) uses $R_0=ZZ^T K$ and recomputes every proof test. [Sample log](logs/witnesses.txt). To regenerate them add `--create`, which overwrites the selected samples. The other stages use the same deterministic construction in the verifier. Floating proposals may vary by BLAS implementation.
* [Optimization](code/search.py) produces [exploratory ratios](logs/search.csv). [Independent high precision](code/precision.py) uses the shifts in that CSV and moment integration. The [output](logs/precision.txt) reports approximate eigenvalues. The printed ball radii in that file describe numerical display precision and carry **no certification** of the eigensolve. [Structural diagnostics](code/structure.py) test the balance and bulk estimates up to 1024 stages in [this table](logs/structure.csv). [Endpoint diagnostics](logs/windows.csv) compare the signed, product and earlier cutoffs.

This research draft and software were produced with substantial OpenAI Codex assistance. The project has not received external peer review.
