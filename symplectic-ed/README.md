# Symplectic matrix approximation and SP-03

The [research draft](symplectic.pdf) gives a proposed counterexample to the Baaijens–Draisma pattern. For the ordinary-transpose squared distance, the written argument and exact finite sums give **$D_4=31\,392$**, whereas the conjecture gives $65\,664$. The proof is computer-assisted and awaits independent review. The Lean formalization covers selected results. It does **not** establish `SP03.GenericCount 4 31392`.

[LaTeX](symplectic.tex) · [Proposed repository report](REPORT.md) · [Research log](RESEARCH.md) · [Axiom audit](logs/axioms.txt) · [Arithmetic run](logs/degree.txt) · [Independent evaluation](logs/direct.txt)

## What the calculation counts

Write $E_{m,r}$ for the generic critical count on the rank $r$ matrices whose row and column spaces are both symplectically isotropic. The scalar degeneration in Section 3 gives $D_m=\sum_{r=0}^m2^{m-r}E_{m,r}$. Each lower-rank limit has a transverse linear problem. Differentiating a critical value in the data rules out escaping matrices. In Section 4 the Euler obstruction coefficients cancel, leaving one Euler characteristic of an open rank stratum. Sections 5–7 evaluate it with the **fixed** Frobenius quadric. The rank-four contributions are

| Limiting rank | Critical matrices on stratum | Branches per matrix | Contribution |
|---:|---:|---:|---:|
| 0 | 1 | 16 | 16 |
| 1 | 8 | 8 | 64 |
| 2 | 520 | 4 | 2,080 |
| 3 | 6,816 | 2 | 13,632 |
| 4 | 15,600 | 1 | 15,600 |
| **Total** | | | **31,392** |

Theorem 6.2 gives an all-rank finite formula. If $B_{m,r}$ are the bundle sums in Section 6, put $\gamma_0=1$ and $\gamma_n=-\sum_{j=1}^n4^j\binom nj^2\gamma_{n-j}$. Then

$$
D_m = 2^m +(-1)^{m-1}\sum_{r=1}^m\gamma_{m-r} B_{m,r}.
$$

The sums evaluate rational identities over characteristic zero. Three prime moduli suffice for the degree by affine Bézout. A fourth modulus tests a different chart construction and evaluator. Both implementations use the same mathematical rule for combining two planes. [The first](code/flags.py) uses a singleton sign block for mixed charts. [The second](code/joint.py) blows up all free entries together with one rectangular factor, including in higher ranks. [Rational checks](logs/check-flags.txt) cover 116 fixed planes through rank four for the first construction and 358 through rank five for the second. The full two-plane sums were evaluated through rank four.

A separate experiment verifies **31,186** disjoint simple roots for a fixed complex dyadic datum. This alone proves a generic lower bound. The additional three balls are in [extra.npz](certificates/extra.npz). The full generic count does not assume the experimental datum is generic.

## Reproduce the results

Run from the Mathematics workspace root with the pinned Lean toolchain, a C++17 compiler, Python, and TeX Live with `latexmk`, AMS classes, Latin Modern, `enumitem`, `microtype`, and `booktabs`. Exact versions are in [versions.txt](logs/versions.txt). The project uses the root [toolchain](../lean-toolchain), [Lake configuration](../lakefile.toml) and [manifest](../lake-manifest.json). Mathlib is pinned at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
python3 -m venv symplectic-ed/.venv
. symplectic-ed/.venv/bin/activate
python3 -m pip install -r symplectic-ed/requirements.txt
lake exe cache get
sh symplectic-ed/check.sh
```

The check runs the Lean project, dependency audit, algebra and chart tests, both finite sums and typesetting. For the full root replay as well, use

```sh
SP03_DATA="$PWD/symplectic-ed/build/data" sh symplectic-ed/check.sh
```

The optional replay fetches missing Holden data from a pinned public GitHub commit and checks [SHA-256 digests](certificates/SHA256SUMS) before use. The data cache in `build/data` is ignored by Git. The numerical experiments do not run during the degree computation.

To make a standalone project with only the SP03 Lake target, use `python3 symplectic-ed/code/package.py` from the workspace root. Add `--with-data` after downloading the four pinned inputs to include the local replay cache in `symplectic-ed/build/SP03.zip`. The archive retains the original Lean pins. The standalone audit covers only SP03, while the archived workspace log includes other projects.

### Formal scope

```sh
lake build
lake env lean Audit.lean
lake env lean symplectic-ed/lean/Dependencies.lean
```

| Module under [lean/SP03](lean/SP03) | Verified statements and assumptions |
|---|---|
| Equations | Finite real and complex matrices, standard sign of $J$, bilinear trace pairing, symplectic tangent test, full quadratic system and unique multiplier over a characteristic-zero field. `GenericCount` uses a nonempty principal Zariski open and a bijection of the entire fiber with `Fin d`. |
| Reduction | Multiplier elimination with the determinant a unit, quartic Gram expansion, reconstruction for the linear system with invertible multiplier. |
| Valuation, Radial | Entrywise differentiation, envelope identities and pole exclusion with explicit order laws and data derivations. The tangent approximation follows from a two-block factorization with integral outer factors and integral second block. The existence of a Puiseux branch and such a factorization is on paper. |
| Planes, LinearCount | Diagonal classification and sign bijection for symplectically self-adjoint roots. `transverse_count` proves the critical count $2^a$ given $T^\top JT=J$, $TR^\top=I$, invertible $UR$ and $-J(UR)^\top J(UR)$ diagonal with two equal halves of distinct nonzero squares. Existence of the basis for general data, simplicity and lifting are written arguments. |
| Cancellation, Inversion, Count | The binomial solution of the vertex recurrence, triangular summation, cancellation and the inverse bundle transform in every rank for arbitrary input integers, rank-four table arithmetic, uniqueness of a generic count, CRT recovery given the three residues, geometric identity and $2^{64}$ upper bound. The contradiction theorem takes `GenericCount 4 31392` as input. |
| Isolation | Abstract fixed-point, injectivity and separation implications. Norm estimates, matrices and individual integer decisions are external. |
| Persistence | `full_zero` verifies a square encoding by the sum of the skew and symmetric equation matrices. `symplectic_lower_bound` proves $n\le d$ given `GenericCount m d`, $n$ roots, positive separation radii and surjective strict derivatives of the lifted map $(U,X)\mapsto(U,F_U(X))$ at those roots. It proves simultaneous persistence and intersection with the generic set. |

The [workspace check](logs/workspace.txt) and [project build](logs/lean.txt) passed. The SP03 dependency audit covered 206 declarations. No project axioms or proof placeholders are used. [Dependencies.lean](lean/Dependencies.lean) prints the principal axiom sets and checks every declaration in imported SP03 modules. The allowed foundations are `propext`, `Classical.choice` and `Quot.sound`. The formalization omits the algebraic-geometric degree argument, characteristic-class machinery, full finite enumeration and individual root replay. No external solver output enters Lean as a theorem.

### Standalone arithmetic

The following commands run inside `symplectic-ed` with the environment activated. The degree programs use only the Python standard library and a C++17 compiler. Keep assertions enabled. No optimization solver, Gröbner computation or path tracking is needed for the main count.

```sh
mkdir -p build
python3 code/degree.py
sh code/recheck.sh
python3 code/check_flags.py
python3 code/check_joint.py
python3 code/general.py 1 2 3
python3 code/systems.py
python3 code/systems.py --emit 2 build/equations.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error symplectic.tex
```

- [degree.py](code/degree.py) generates integer weights, compiles [localize.cpp](code/localize.cpp) and recovers the degree. The entire stream of input records for each call has a logged SHA-256 digest. The seeds are 1234, 57601 and 8219. The [direct evaluator](code/direct.cpp) reads [joint.py](code/joint.py) records and uses seed 247803 and prime 998244353. Its columns are $m,r,p,B_{m,r}\bmod p$ and number of flag pairs.
- [general.py](code/general.py) implements the unrestricted finite formula over the rationals. It uses the two successive lists of powers of ten in Theorem 6.2. Its cost grows rapidly. [The recorded run](logs/rational.txt) covers ranks one through three.
- [check_flags.py](code/check_flags.py) works over the rationals with initial segments of $(1,13,151,2039,23041)$. [check_joint.py](code/check_joint.py) tests the Schur complement and row operations of Proposition 6.1 using symbolic variables and two product columns. [Symbolic tests](logs/joint.txt) cover all pivot types.
- [systems.py](code/systems.py) generates ordinary, skew, localized quartic and polynomial Stein systems. It checks the rank-one saturated quotient over $\mathbb Q$, symbolic determinant identities at ranks one and two, integer examples in ranks three and four, and the zero-coupling signs. The matrix seed is 2309. The printed rank-one length is specific to $\operatorname{diag}(2,3)$. The rank-four proof uses no quotient-algebra length.
- [Arithmetic log](logs/degree.txt) · [direct log](logs/direct.txt) · [symbolic log](logs/algebra.txt). The two evaluators each process all ten $(m,r)$ cases. The recorded runs took 48 s and 31 s including compilation. Both reciprocal arrays have 8,000,001 signed 32-bit entries. The two runs recorded peak child RSS of about 114 MB and 174 MB, including the compiler. The programs have no numerical precision parameter. The [earlier fourth-prime log](logs/direct-original.txt) used the first generator with the direct evaluator. Its system profiler lacked access to clock-rate statistics. The current fourth-prime run uses the joint construction and Python process accounting.

### Root checks and discovery

```sh
python3 code/inputs.py build/data
python3 code/check_equations.py
python3 code/verify.py build/data/rank[1234].npz
python3 code/extend.py build/data/rank4.npz certificates/extra.npz
python3 code/discover.py build/data/rank2.npz 50 build/new2.npz
python3 code/discover.py build/data/rank3.npz 200 build/new3.npz
python3 code/discover.py build/data/rank4.npz 1200 build/new4.npz
python3 code/extend.py build/data/rank4.npz build/new4.npz
```

[Discovery](code/discover.py) uses NumPy binary64, a seed of 301291 for each rank, triangular parameter loops, tangent prediction and adaptive Newton correction. Its filter is heuristic. The archived centers make the exact test independent of path reproducibility. BLAS differences can change the discovery sequence or the inverse proposal. [verify.py](code/verify.py) reconstructs the full equations and Jacobian with integer arithmetic. The numerical inverse is only a proposal. [extend.py](code/extend.py) uses the pinned old radii for separation and verifies each new ball. Run the archive check first to establish the old contractions.

The [symbolic comparison](logs/equations.txt) checks the verifier's equations and Jacobian through rank four against symbolic differentiation. It also checks rejection of a duplicate and a perturbation.

| Rank | Archived candidates / passed | Loops / failed | New candidates / passed | Completeness by experiment |
|---:|---:|---:|---:|---|
| 1 | 4 / 4 | 0 / 0 | 0 / 0 | No |
| 2 | 24 / 24 | 50 / 1 | 0 / 0 | No |
| 3 | 543 / 543 | 200 / 36 | 0 / 0 | No |
| 4 | 31,183 / 31,183 | 1,200 / 256 | 3 / 3 | No |

[Archive rerun](logs/roots.txt) · [discovery log](logs/discovery.txt) · [extra certificates](logs/extra.txt) · [input digests](logs/hashes.txt). Time is in seconds. The process RSS field from `getrusage` is in bytes on the recorded macOS host. The largest recorded discovery run used about 180 MB. Rank-four verification took 278 s and the extra separation run about 0.31 s. Source data and the original search are credited to [Sidney Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/holden-sp-continuations-2026-09-14/SP-03/submitted). No data have been uploaded or submitted.
