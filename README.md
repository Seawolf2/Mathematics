# Mathematics

Some mathematical results I found with AI. Project pages explain which results are checked in Lean 4.

## Papers

| Paper | Research and verification status | Materials |
| --- | --- | --- |
| An effective equation for the Bohr radius of the tridisc | Lean proves the unique limiting equation for the full scalar class, matching bounds, polynomial sharpness and an explicit rate. Separate exact-arithmetic calculations give a practical numerical interval. | [Project](tridisc-bohr-radius/README.md) · [PDF](tridisc-bohr-radius/tridisc.pdf) · [LaTeX](tridisc-bohr-radius/tridisc.tex) · [Axioms](tridisc-bohr-radius/logs/axioms.txt) · [Verification report](tridisc-bohr-radius/verification/report.pdf) |

## Building and checking the Lean proofs

The build and audit commands run from the repository root.

```sh
lake build
lake env lean Audit.lean
```

The default build checks `TridiscBohr`. The audit rejects project declarations that depend on axioms other than `propext`, `Classical.choice`, and `Quot.sound`. See [Audit.lean](Audit.lean).

| Library | Lean entry point | Build command |
| --- | --- | --- |
| `TridiscBohr` | [TridiscBohr.lean](tridisc-bohr-radius/lean/TridiscBohr.lean) | `lake build TridiscBohr` |
