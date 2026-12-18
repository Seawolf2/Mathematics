# Proposed PF-01 update

**Proposed status — partially resolved.** This is a draft for review. It has not been submitted upstream.

The real PSD rank of the order-nine subset-intersection matrix lies in **[5, 6]**. A Lean 4 proof excludes size four for arbitrary real symmetric PSD factors, with no restriction on individual ranks, symmetries or coordinates. The proof also gives a lower bound of five for every larger order. The exact ranks at seven and eight remain in [4, 5].

## Evidence for review

The [paper](subset-intersection-psd-rank.pdf) and [source](subset-intersection-psd-rank.tex) give the proof in Theorem 1.1 and Sections 2–4. A rank-nine pairing through the ten-dimensional symmetric space forces one factor side to be linear in the incidence vectors, with at most one additional direction on the other side. Restricting to eight coordinates allows complementary sums. A proportionality lemma produces a single PSD column sum that preserves all prescribed traces, forcing a family of projections. Five independent symmetric differences would then anticommute with a fixed indefinite four-by-four matrix. At most four can do so.

[PF01.no_four_nine](lean/PF01/Bound.lean) and [PF01.interval_nine](lean/PF01/Results.lean) establish the exclusion and both endpoints. [PF01.eight_exclusions](lean/PF01/Bound.lean) limits order-eight size-four span pairs to (8,10), (9,9) and (10,8). The upper proof verifies the scaled graph bound in the earlier Holden archive. [Reproduction](README.md) and the [audit](AUDIT.md) describe the exact dependencies.

The paper also offers results for conventional review outside Lean. It excludes (7,7), (7,8) and (8,7) at seven, gives rank-one count bounds by span dimension, excludes size r at order r(r+1)/2−1 for r≥4, and extends this to a growing interval for larger r. These claims should be evaluated separately from the machine-checked statements.

## Credit and limits

Retain the [original PF-01 entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/nonnegative-and-positive-factorizations/PF-01/README.md), including credit to Fawzi et al., Vandaele–Glineur–Gillis, Colbrook and Holden. The present work builds on the graph construction, trace-span framework and projection obstructions described there and in the submitted archives. The mathematical development, computations, paper and Lean code were produced with OpenAI Codex. There has been no external human peer review or independent certification of priority.

No new exact value for the family or any previously unresolved order is claimed. Keep the single family entry open for further work.
