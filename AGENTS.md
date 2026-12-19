# Mathematics workspace

Use this repository for mathematical research, notes, computations, and formal proofs. Work in the relevant project directory and apply any `AGENTS.md` files that govern the files you edit. Give new bodies of work descriptive top-level directories and add a link to the root README when there is material to index.

## Mathematical work

- Give each new problem its own subdirectory. The goal is to produce a LaTeX source file that states the problem and presents the claimed solution, and a Lean 4 proof that fully verifies that solution under the same hypotheses. Check that the proof compiles without `sorry` or unproved assumptions introduced for the problem.
- Format papers using the AMS-LaTeX `amsart` document class.
- State definitions, hypotheses, and conclusions precisely. Record any interpretations that affect the result.
- Justify key proof steps and label conjectures, incomplete arguments, and computational evidence. Cite sources for results, data, and methods used.
- Keep editable sources and the inputs needed to reproduce results with their project. Record relevant tool versions, dependencies, and commands when they affect reproducibility.
- Check deliverables with the project's tools where available. For formal proofs, report exactly which statements were checked, including any extra hypotheses and any gaps between the formal statement and the written claim.

## Declaration of AI assistance

Place an unnumbered `Declaration of AI assistance` section immediately before the references in each AI-assisted paper. Use the standard LaTeX wording below when it applies. Adapt the model name and description of its contributions to the work on that paper.

```latex
\section*{Declaration of AI assistance}

GPT 6.3 Astra, used through OpenAI Codex, generated the manuscript, the Lean
formalization, and the computational experiments.
```
