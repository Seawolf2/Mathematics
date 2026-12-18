# Real PSD rank of subset-intersection matrices

[Paper](subset-intersection-psd-rank.pdf) · [LaTeX](subset-intersection-psd-rank.tex) · [Lean](lean/PF01.lean) · [Dependency audit](AUDIT.md) · [Research log](RESEARCH.md) · [Proposed catalog report](REPORT.md)

**Partial result for [PF-01](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/PF-01/README.md).** Lean proves that no size-four real PSD factorization exists for the order-nine matrix. The exact value at nine is either five or six. No new exact rank is claimed.

| Order | Dimensions | Real PSD rank | Evidence |
|---|---|---|---|
| 5 | 10 × 10 | 4 | Colbrook's lower bound, size-four graph certificate |
| 6 | 20 × 20 | 4 | Monotonicity from five, size-four graph certificate |
| 7 | 35 × 35 | 4–5 | Lean interval, written exclusion of three span pairs |
| 8 | 70 × 70 | 4–5 | Lean interval and span restrictions |
| 9 | 126 × 126 | **5–6** | Lean interval covering arbitrary real factors |

For even order the original row and column index sets coincide. If one side is linear in the subset incidence vectors and the other has at most one extra direction, complementary sums convert the trace constraints into a proportionality problem on a balanced slice. The proof converts its solution to projection-valued subset sums and uses anticommutation of disjoint differences. At nine, one can always reach this situation by restriction to eight. No factor equivariance or constant rank is assumed.

The [paper](subset-intersection-psd-rank.pdf) also gives written lower bounds at and below triangular numbers, an order-seven restriction, and rank-one counts depending on span dimension. These extensions are outside the machine proof. See [AUDIT.md](AUDIT.md) for the exact scope. The proof does not use the numerical searches or any external solver certificate.

## Verify

Run from the Mathematics repository root with Elan, Git, Python and TeX Live including pdfLaTeX, latexmk, Latin Modern, amsart, mathtools, booktabs and microtype. The workspace [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and all Lake dependencies. Keep the manifest when populating the cache.

```sh
lake exe cache get
lake build PF01
lake env lean subset-intersection/lean/Check.lean
lake env lean subset-intersection/lean/PF01.lean
lake env leanchecker -v PF01
```

The complete check also builds the other workspace libraries, runs the cross-project audit, regenerates the finite certificates in a temporary build directory, compares the files, checks the arithmetic and saved table, and compiles the paper.

```sh
python3 -m venv subset-intersection/build/env
. subset-intersection/build/env/bin/activate
python3 -m pip install -r subset-intersection/requirements.txt
sh subset-intersection/check.sh
```

CI uses only the arithmetic dependencies SymPy and mpmath. The search requires NumPy and SciPy. The recorded run used Python 3.15.2 on arm64 macOS, NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0 and mpmath 1.3.0. Run without Python optimization flags. The local check outputs are [here](logs/check.txt). The [workflow](../.github/workflows/subset-intersection-psd-rank.yml) has not been exercised on a remote runner.

## Independent programs

The following commands run inside this directory.

```sh
mkdir -p build
python3 code/verify.py
python3 code/generate.py build/regenerated
python3 code/verify.py build/regenerated
python3 code/instances.py 7 build/m7.npz
python3 code/algebra.py --export build/constraints7.jsonl
python3 code/counts.py
python3 code/tables.py
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error subset-intersection-psd-rank.tex
```

* [verify.py](code/verify.py) imports only the standard library. It checks the archived positive scales, dimensions and polynomial remainders exactly for all 22,501 entries. It separately enumerates all nonzero eigenvalue sign patterns in dimension four. [generate.py](code/generate.py) produces the compact input data.
* [instances.py](code/instances.py) generates the original intersection matrix in complementary column order. Each NPZ includes incidence arrays, the matrix, and floating-point Gram roots for the Colbrook and Holden constructions. For row index i and column index j the factors are X[i] X[i]ᵀ and Y[j] Y[j]ᵀ. Use the integer verifier for exactness.
* [algebra.py](code/algebra.py) checks symbolic identities and can export the unrestricted Gram equations. In the JSON Lines output each record after the header gives i, j, the target and a list of variable quadruples. Sum their monomials with multiplicity. Root entries are numbered from zero in row-major order, first all X roots, then all Y roots. The order-seven size-four system has 1,120 variables and 1,225 equations. There is no infeasibility verdict for that system.
* [counts.py](code/counts.py) reproduces exploratory incidence computations from [RESEARCH.md](RESEARCH.md). [tables.py](code/tables.py) reads the two saved result files. The [order-nine exclusion](lean/PF01/Bound.lean) is checked directly by Lean, including the mathematical meaning of the support counts. There is no separate SOS refutation.

For an independent numerical rerun, the following replaces the saved discovery outputs. The seed and iteration cap are fixed. BLAS and optimizer differences can change the trajectories. No solver run is used to accept a mathematical claim.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 code/discover.py > logs/search.txt
python3 code/tables.py > logs/table.txt
```

[Runs](logs/runs.csv) give final error and stop reason. [Details](logs/details.json) also stores sampled losses, eigenvalues and numerical ranks computed using 1e-7 times the largest eigenvalue of each factor. See [the table](logs/table.txt).

## Reading the exact data

In [graph9.json](certificates/graph9.json) and the analogous files, the shape is the rectangular array size from equation (6) of the paper. Each integer row gives the pole numerator followed by the transverse numerators, ordered by lexicographic k-subsets. Section 6.2 specifies all radicals, scaling, zero padding and the decoder. [support.json](certificates/support.json) lists four signs followed by the numbers of allowed symmetric entries for annihilation and for anticommutation. Sign cancellation is only a necessary condition for an entry to survive. The checker uses it for an upper bound.

The historical checks are optional. For a local checkout of the two September submissions, run the following with the path to the upstream references directory. The [script](code/upstream.py) verifies its inputs against embedded SHA-256 checksums, then runs the upstream programs on temporary copies. The authors' research packages remain in their original repository.

```sh
python3 code/upstream.py /path/to/OpenProblemsInNLA/references build/upstream
```

The paper and code were produced by OpenAI Codex during AI-assisted research. No external human review or priority determination is asserted.

## Standalone archive

From this directory in the original Mathematics workspace, `python3 code/bundle.py` writes `build/subset-intersection-psd-rank.zip`. It includes the project, a PF01-only Lake target, a scoped root audit, the same toolchain and pinned dependencies, and CI. The preserved logs record the original workspace run. The single-library audit in [lean/Check.lean](lean/Check.lean) applies unchanged.
