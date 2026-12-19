# Mathematics

Some mathematical results I found with AI. Project pages explain which results are checked in Lean 4.

## Papers

| Paper | Research and verification status | Materials |
| --- | --- | --- |
| Beyond the Baaijens–Draisma conjecture for symplectic matrix approximation | Proposed SP-03 counterexample. The manuscript and two finite-sum evaluators give $D_4=31{,}392$. Lean verifies selected steps and conditional arithmetic. Independent root checks certify 31,186 simple points. | [Project](symplectic-ed/README.md) · [PDF](symplectic-ed/symplectic.pdf) · [LaTeX](symplectic-ed/symplectic.tex) · [Axioms](symplectic-ed/logs/axioms.txt) · [Report](symplectic-ed/REPORT.md) |
| Recursive refreshing and two-sided estimation for HODLR approximation | Partial progress on RE-03. The manuscript gives a nonadaptive upper bound with a logarithmic gap in the depth at fixed accuracy. Lean verifies the oracle model, baseline bounds, separability and parts of the new analysis. The full randomized bounds have written proofs. | [Project](hodlr-query/README.md) · [PDF](hodlr-query/hodlr.pdf) · [LaTeX](hodlr-query/hodlr.tex) · [Axioms](hodlr-query/logs/axioms.txt) · [Report](hodlr-query/REPORT.md) |
| Positive semidefinite rank near the symmetric dimension bound for subset-intersection matrices | Partial progress on PF-01. Lean excludes all size-four factorizations at order nine and proves $5\le r(9)\le6$. It also restricts the factor spans at eight and verifies a general graph upper bound. The paper gives further results at seven and near triangular numbers. | [Project](subset-intersection/README.md) · [PDF](subset-intersection/subset-intersection-psd-rank.pdf) · [LaTeX](subset-intersection/subset-intersection-psd-rank.tex) · [Axioms](subset-intersection/logs/axioms.txt) · [Report](subset-intersection/REPORT.md) |
| Positive transport in the Radau IIA stage factorization and certificates for the spectral disk | Partial progress on IE-27. A written power bound forces the proposed radius to approach one along unbounded admissible sequences. Lean verifies the elimination signs, transport estimates, shift bounds and certificate implications. Independent interval checks cover 2–160, 192, 224 and 256 stages. The universal disk remains open. | [Project](radau-disk/README.md) · [PDF](radau-disk/radau.pdf) · [LaTeX](radau-disk/radau.tex) · [Axioms](radau-disk/logs/axioms.txt) · [Report](radau-disk/REPORT.md) |
| A complementary dimension bound and a sharp four-dimensional constant for Nyström selection | Partial progress on TR-03. Lean verifies the two-level four-dimensional optimum and maximizers, the unrestricted $R_{4,2}$, both endpoints, a transfer theorem and an exchange inequality. The general two-level equality criterion, quantitative gaps and square-root upper bound have written proofs. The sharp joint order remains open. | [Project](spectral-minimax/README.md) · [PDF](spectral-minimax/minimax.pdf) · [LaTeX](spectral-minimax/minimax.tex) · [TR-03 axioms](spectral-minimax/logs/axioms.txt) · [Two-level axioms](spectral-minimax/logs/nystrom-axioms.txt) · [Report](spectral-minimax/REPORT.md) |
| An effective equation for the Bohr radius of the tridisc | Lean proves the unique limiting equation for the full scalar class, matching bounds, polynomial sharpness and an explicit rate. Separate exact-arithmetic calculations give a practical numerical interval. | [Project](tridisc-bohr-radius/README.md) · [PDF](tridisc-bohr-radius/tridisc.pdf) · [LaTeX](tridisc-bohr-radius/tridisc.tex) · [Axioms](tridisc-bohr-radius/logs/axioms.txt) · [Verification report](tridisc-bohr-radius/verification/report.pdf) |

## Building and checking the Lean proofs

The build and audit commands run from the repository root.

```sh
lake build
lake env lean Audit.lean
```

The default build checks the libraries listed in the Lake configuration. The audit rejects project declarations that depend on axioms other than `propext`, `Classical.choice`, and `Quot.sound`. See [Audit.lean](Audit.lean).

| Library | Lean entry point | Build command |
| --- | --- | --- |
| `SP03` | [SP03.lean](symplectic-ed/lean/SP03.lean) | `lake build SP03` |
| `RE03` | [RE03.lean](hodlr-query/lean/RE03.lean) | `lake build RE03` |
| `PF01` | [PF01.lean](subset-intersection/lean/PF01.lean) | `lake build PF01` |
| `IE27` | [IE27.lean](radau-disk/lean/IE27.lean) | `lake build IE27` |
| `TR03` | [TR03.lean](spectral-minimax/lean/TR03.lean) | `lake build TR03` |
| `Nystrom` | [Nystrom.lean](spectral-minimax/lean/Nystrom.lean) | `lake build Nystrom` |
| `TridiscBohr` | [TridiscBohr.lean](tridisc-bohr-radius/lean/TridiscBohr.lean) | `lake build TridiscBohr` |
