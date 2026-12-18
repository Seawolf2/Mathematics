# An effective equation for the Bohr radius of the tridisc

[Paper](tridisc.pdf) · [LaTeX](tridisc.tex) · [Lean entry point](lean/TridiscBohr.lean) · [Theorem and axioms](logs/axioms.txt) · [Research notes](research.md)

The result is an exact **limiting equation** for the full scalar class. The numbers in its definition come from finite integer and rational computations. No presumed extremal family, operator realization theorem or numerical solver enters the proof. The question of a small explicit family giving the same constant remains open here. GPT 6.3 Astra generated the manuscript and its mathematical proof. The manuscript has not been peer reviewed.

## Formula

For each positive integer $n$, take $M=12n^5$, $I=\{0,\ldots,n-1\}^3$ and $G_R=\{(u+iv)/M:u,v\in\mathbb Z,\ u^2+v^2\le R^2 M^2\}$. Run over tables $b\in G_2^I$ with $b_0=0$. Put

$$
d_b=\max\left(1,\max_{z\in G_1^3}\Re\sum_{\alpha\in I} b_\alpha z^\alpha\right),
\qquad P_n(x)=\max_b \frac{\sum_{\alpha\in I}\lfloor M|b_\alpha|\rfloor x^{|\alpha|}}{M(d_b+1/n)}.
$$

Then $K_3$ is the **unique** $0\le x<1$ with $\lim_{n\to\infty} P_n(x)=1$. In particular the right side does not query a Bohr radius or quantify over functions on an open domain.

Theorem 1.2 gives rational lower and upper bounds at any finite level. Taking $n=2^b(4b+6)$ ensures width at most $2^{1-b}$. Section 4 gives a deterministic sequence of Gaussian rational Schur polynomials. The first failed grid radius $U_n$ converges to $K_3$ from above. The complete enumeration is **impractical even at level 2**. The finite error bound concerns accuracy, with no efficiency claim.

Separate analytic estimates with integer checks give

$$
0.270082958595 < K_3 < 0.284085564879757.
$$

These decimals are supplementary. They do not coincide, and the right endpoint has no proved optimality. The matching bounds in the theorem are at the root of the limiting equation.

## What Lean proves

All names below are in the namespace `Tridisc`.

| File | Checked content |
| --- | --- |
| [Series](lean/TridiscBohr/Series.lean) | `Schur`, `Bohr`, `radius`, `Pos.coeff` and torus Fourier extraction |
| [Reduction](lean/TridiscBohr/Reduction.lean) | Finite sums versus unconditional summability, scalar normalization and the affine Schur polynomial |
| [Grid](lean/TridiscBohr/Grid.lean) | Rounding, lattice evaluation error, `counterexample_spec` for any failed table |
| [Bounds](lean/TridiscBohr/Bounds.lean) | Infinite geometric tails, coefficient approximation and `certified_lower` |
| [Envelope](lean/TridiscBohr/Envelope.lean) | Continuity, scaling and crossing of the auxiliary supremum |
| [Equation](lean/TridiscBohr/Equation.lean) | Finiteness of both maxima, `panel_error`, convergence `panel_limit` and the definition `Equation` |
| [Exact](lean/TridiscBohr/Exact.lean) | `exact_radius`, `root_greatest`, `sharp` and `extremizing_sequence` |
| [Bracket](lean/TridiscBohr/Bracket.lean) | `bracket`, `upper_limit` and eventual witnesses `upper_witness` |
| [Rate](lean/TridiscBohr/Rate.lean) | Width bound at every level and the explicit dyadic `rate` |

`HolBohr` quantifies over $f:\mathbb C^3\to\mathbb C$ differentiable over $\mathbb C$ on the open tridisc, with the given coefficient expansion expressed by `HasSum` at every interior point and norm at most one. Outside the tridisc the function is arbitrary. The conclusion requires summability as well as a bound on the sum. Lean proves that the root is the greatest such radius. It separately proves the statement for all bounded convergent power series. As in the question the expansion is supplied. The development does not construct Taylor coefficients from differentiability alone. Polynomial witnesses have verified differentiability. There is no Schur–Agler restriction.

The formal proof is independent of Python. It verifies the finite comparison rules symbolically for all levels and all tables. Section 6's auxiliary numerical examples, the Python code itself and the higher-dimensional extension are outside the formal proof. The proof checks an arbitrary failed table. Lexicographic tie-breaking in the reference program is immaterial to its correctness.

## Verification report

The [review](verification/report.pdf) ([LaTeX](verification/report.tex)) covers the two theorems, the numerical examples and the extension to fixed dimensions. A separate [Lean file](verification/Verify.lean) proves the integer square root formula, finiteness of the family of rational polynomials, rationality of the endpoints for rational inputs, and convergence of the individual witness radii. The [independent numerical check](verification/check.py) uses scalar series division for the tridisc and a multinomial formula for the bidisc. The decimal bounds and the dimension extension remain outside Lean.

With the pinned dependencies available, run this command from the workspace root to repeat the exact calculations, rebuild the project in a temporary directory, audit all 11 modules including the additional proofs, and replay them in the Lean kernel. See the [recorded run](verification/replay.txt).

```sh
python3 -I -O tridisc-bohr-radius/verification/replay.py
```

To compile the review, run `latexmk -pdf -halt-on-error report.tex` in `verification/`.

## Reproduction

The workspace pins Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` via Tau Ceti. Run the Lean checks from the [workspace root](../README.md).

```sh
lake build
lake env lean tridisc-bohr-radius/lean/TridiscBohr.lean
lake env lean tridisc-bohr-radius/lean/Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v TridiscBohr
```

An initial build requires the pinned packages and toolchain. The default target is `TridiscBohr`. The project audit rejects any dependency outside `propext`, `Classical.choice`, and `Quot.sound`. See [project audit](logs/check.txt), [workspace build](logs/build.txt), [workspace audit](logs/audit.txt) and [versions](logs/versions.txt).

An [earlier standalone build](logs/standalone.txt) used a fresh project build directory and the shared pinned dependency cache. [Lean kernel replay](logs/replay.txt) rechecked all ten project modules from their imports. This uses Lean’s own kernel, with the imported Mathlib environment as a dependency.

Run the following in the directory containing this README. The three exact checks use the Python standard library only, including integer square roots and rational arithmetic. Python 3.10 or newer is needed.

```sh
python3 -I -O code/equation.py
python3 -I -O code/verify.py
python3 -I -O code/comparisons.py
latexmk -pdf -interaction=nonstopmode -halt-on-error tridisc.tex
```

* [equation.py](code/equation.py) implements the finite maxima and enclosure algorithm. Its default [checks](logs/equation.txt) exhaust level 1 and exercise components at level 2. The other printed levels show the theoretical widths and sizes. The opt-in command `python3 code/equation.py --level 1 --t 1/2` gives the first interval.
* [verify.py](code/verify.py) reads [certificate.json](code/certificate.json), checks the three-state unitary identity, and verifies a strict excess through degree 34. The [output](logs/verify.txt) includes three negative controls.
* [comparisons.py](code/comparisons.py) checks the homogeneous lower estimate and independently reconstructs the bidisc finite Schur example by polynomial division. See [output](logs/comparisons.txt).

For the exploratory floating-point search, install [the two pinned dependencies](code/requirements.txt) in a Python environment and run

```sh
python3 -m pip install -r code/requirements.txt
python3 code/search.py
```

The [search log](logs/search.txt) records the seeded runs. Small differences across numerical libraries can occur. The [research notes](research.md) describe parameter selection and the independent check.
