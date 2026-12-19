# RE-03 · HODLR matrix–vector queries

**Partial result, December 18, 2026.** [Manuscript](hodlr.pdf) · [AMS-LaTeX](hodlr.tex) · [Proposed repository report](REPORT.md) · [Research log](RESEARCH.md) · [Sources and reproduction limits](SOURCES.md) · [Formal scope](FORMAL.md)

For fixed real input, proper output, and success probability at least 0.99, the manuscript proposes and proves on paper the nonadaptive upper bound

$$O\left(\min\{n,\ kL\log(2L)+kL/\varepsilon+k/\varepsilon^2\}\right).$$

Together with [Holden's lower bound](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/submission/manuscript/re03_extended_results.pdf), this matches up to universal constants when $\varepsilon\log(2L)\le 1$. At fixed accuracy a factor $O(\log(2L))$ remains. This is an unreviewed mathematical claim. The Lean proofs cover the measurable oracle model, elementary unconditional query bounds and parts of the analysis. They do **not** establish the displayed upper bound or Holden's lower bound.

## Reproduce locally

Use the Mathematics repository root. Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned by [lean-toolchain](../lean-toolchain) and [lake-manifest.json](../lake-manifest.json). The Lake target is [RE03](../lakefile.toml). Numerical runs used CPython 3.15.2, NumPy 2.5.5 and SciPy 1.18.1, with Accelerate on arm64 macOS. See [environment](logs/environment.txt). The PDF uses pdfLaTeX, latexmk, amsart, Latin Modern, microtype, mathtools, xcolor, hyperref and booktabs.

```sh
python3 -m venv /tmp/re03-env
. /tmp/re03-env/bin/activate
python -m pip install -r hodlr-query/requirements.txt
lake exe cache get
FULL=1 sh hodlr-query/check.sh
```

Without `FULL=1` the check reads both saved datasets, runs the independent checks, the small game and a short fresh benchmark. Full mode regenerates both complete grids under a new temporary directory and checks them. It prints that location. The proof and typesetting steps refresh the project logs and PDF. The [CI recipe](../.github/workflows/re03.yml) runs full mode. Local runs establish no hosted CI status.

For just the proofs, run `sh hodlr-query/build.sh`. For the full repository use `lake build` and `lake env lean Audit.lean`. [Build](logs/lean.txt) · [Principal axioms](logs/axioms.txt) · [Every project declaration](logs/audit.txt) · [Workspace check](logs/workspace.txt).

For the numerical and paper commands individually, start in this subdirectory.

```sh
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1
python experiments/benchmark.py --out /tmp/re03-main
python experiments/check.py /tmp/re03-main/runs.csv
python experiments/scaling.py > /tmp/re03-scaling.csv
python experiments/summarize.py /tmp/re03-scaling.csv
python experiments/game.py
sh paper.sh
```

## Where the evidence lives

| File | Purpose |
| --- | --- |
| [algorithms.py](experiments/algorithms.py) | Callable recovery routines with one-vector forward and transpose requests, plus shell estimates and recursive refreshing |
| [benchmark.py](experiments/benchmark.py) | Fixed matrix generators, opaque oracle, independent recursive evaluator, trial seeds and counts |
| [game.py](experiments/game.py) | Harmonic and compressed splits, grid enumeration, finite minimax program, test cuts and small demonstrations |
| [check.py](experiments/check.py) | Rational checks, direct spectral formula, noisy truncation tests, rectangular estimates, separate optimum computation |
| [runs.csv](data/runs.csv) | 6,512 main rows with forward and transpose counts, errors, rank-checked output losses, tolerances and squared excess by level |
| [scaling.csv](data/scaling.csv) | 1,260 more rows crossing both ranks, three depths and two tolerances |
| [Summary](logs/checks.txt) · [Matched grid](logs/scaling.txt) · [Game](logs/game.txt) | Actual local outputs. A zero in a size field of the scaling summary means aggregation over that field. |

Every solver gets only the vector callback and public parameters. The evaluator separately computes optimum errors from the inputs. Each batch column is one charged query. The seeds and generators are the source data. With different BLAS libraries, tied singular vectors, reduced-rank choices and downstream failures can differ. The independent checks compare invariants with tolerances rather than expecting byte identity across platforms.

## Interpreting the implementations

For the main grid, $s=k+1+\lceil k/(4\varepsilon)\rceil$, $t=2s+2$. The randomized SVD variant uses the computed bases for transpose probes. Generalized Nyström and perforated variants use independent Gaussian designs and one or two buckets. Holden's experimental variant uses $L-1$ buckets and shared regression of width $2k+(L-1)s+s+2$. The shared-only variant uses one bucket. Adaptive allocation evaluates a two-probe proxy and can double $s$ and the corresponding regression provision. The global solver uses two width-$sL$ sketches and 18 iterations. The two-color recursive pilot refreshes intervals of length $h$ at width $sh$. The inexpensive refinement uses width $\max(2s+2,sL)$ and splits equally. Trial results are descriptive. Under these budgets failures are frequent, and many sketches exceed $n$. The separate Holden theorem-width mode computes the budget with exact fractions and uses the exact fallback throughout the main grid.

The paper's full game is deliberately finite but too large to run for these sizes. `finite_grid_solver` exposes its parameters and falls back to basis queries when its budget reaches $n$. The experiment ran that cap and six small games with 14 covariance pairs, a tighter experimental slack and reduced widths. The executable numerical routines use floating-point cutoffs. They do not certify the constants in the information bound. [Source notes](SOURCES.md) explain how to reproduce the available upstream checks and which programs are missing.

## Standalone repository

Run `python package.py` in this directory to generate `dist/RE03.zip` with a single-library Lake configuration, the pinned manifest, checksums, the workflow and the research files. In the extracted root run `shasum -a 256 -c SHA256SUMS.txt` before rebuilding. The [local full check](logs/full-check.txt) and [same-machine byte comparison](logs/reproduction.txt) document the seeded rerun. Temporary directory paths in saved logs are abbreviated.
