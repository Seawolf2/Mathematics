# Source review and provenance

Research date December 18, 2026. This is an informal check. The results below were derived or checked in the course of writing the paper. They have no external referee certification.

## Primary materials

- [RE-03](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RE-03/README.md) gives the model and status. The checked README reports the problem as partially resolved, with a last-check date of September 13.
- [Chen, Duman Keles, Halikias, C. Musco, C. Musco and Persson](https://arxiv.org/abs/2407.04686), SODA 2025, arXiv v2. I used the PDF for the definitions and main statements, peeling and noise model, the parameter choice in (5.31), the limitation at the end of Section 6, the reported experiments, the questions in Section 8 and the randomized SVD comparison in Appendix A. Their proof gives a squared expectation that allows Markov on excess. Taking the internal tolerance of order $\varepsilon/L$ gives the $kL^4/\varepsilon^3$ comparison. The accuracy lower bound has a dimension restriction. The numerical implementations here are independent dense versions with widths stated in the project README.
- [Holden, Sharper bounds for RE-03](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/submission/manuscript/re03_extended_results.pdf), [repository packaging notes](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/README.md), [informal Codex review](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/independent-review.md). The source bundle includes the main TeX, two-stage section, accuracy appendix, earlier paper and verifier, proof review guides, assembly notes, implementation modules, and historical reports. The attributed PDF differs editorially from the original ZIP. The separate review is AI-generated. It does not constitute peer review.
- [Bhatt, Alexanderian and Chen](https://arxiv.org/abs/2611.40382) use a tolerance against the whole matrix and adaptive rank selection. That can be useful when the ranks are unknown. It does not give a prescribed-rank relative-to-optimum guarantee. The accompanying [MATLAB repository](https://github.com/SMART-Algebra/Adaptive-Matfree-HODLR) is a separate line of work.
- Other related search hits included [HSS approximation](https://arxiv.org/abs/2505.16937), [hierarchical matrix recovery](https://arxiv.org/abs/2610.04574), [structured matrix recovery](https://arxiv.org/abs/2212.09841), [sparse approximation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.85) and [a structured linear-subspace solver](https://github.com/andotheror/matvec-structured-matrix-approx). Their formats or objectives differ. The paper also cites the SVD, Gaussian range finding, concentration, minimax and entropy tools it uses.

The search included web, GitHub-indexed material and arXiv full-text matches for HODLR query complexity, newer matvec approximation after September 13, RE-03, Holden and AI-assisted proofs. I found no later public proof matching the precise target in those results. This search cannot settle novelty, priority or the state of every fork.

## Independent mathematical checks of the September bounds

I used the mathematical sources directly. For the depth and accuracy lower bounds the manuscript supplies a new derivation with a common two-sided iid Gaussian experiment. It recovers the same orders without depending on an external computational claim. The following are additional checks on the submitted argument.

1. The right singular projectors in the truncation inequality differ by Frobenius norm at most $\sqrt{2k}$. Decomposing noise along the leading left projector and its complement leaves only the tail in the mixed term. The subsequent inequality uses $2f\sqrt a\le f^2+a$, giving coefficients 4, 6 and $4\sqrt{2k}$ in the deterministic estimate. The isotropic trace calculation then gives $4+4\sqrt2<10$ for the linear error term.
2. The right-space miss has variance factor $k/(s-k-1)$ from the reciprocal of a chi square with $s-k+1$ degrees of freedom. Conditional on this space the left design is independent of the orthogonal residual. The Schur complement of each design column gives $1/(t-r-1)$. Sibling masking couples targets, but summation of the two orientations charges any past residual entry at most once per side. The factor from hashing is $1/B$ on each side.
3. In the submitted two-stage pilot take $h=L-1$, $\eta=\varepsilon/500$, $B=h$. Then $\alpha\le\eta$, $\beta=1/1000$, $\gamma^2\le\eta/1000$. The manuscript's $r_0<0.01$ and $c_0<0.02$ imply $S<2O$ for $O>0$, and $S=0$ for zero optimum. The sum of the retained range misses is at most $3\eta O$ in expectation.
4. Given the pilot, the embedded design for a sibling row space is independent of all the other designs and residuals used on its column interval by orthogonality. A common rotation acts on the coefficient errors. The individual variance is $\|e_j\|^2/(p-r_j-1)$, allowing different denominators. The sum over levels contributes $h$, not one. With the submitted width the total excess bound is $6\eta O$. The resulting Markov probability is at most 0.006. The pilot costs $2h^2(s+t)$, the final design has dimension at most $2k+sh$ and its width includes the $kh/\eta^2$ term. These checks recover the stated September upper order.
5. On the lower side, the unexplored iid noise after both query types lies on the product of the two orthogonal complements. A known right scaling changes the loss, while the simulation preserves query count. The available dimension in the depth packing is at least $15m/16+1$ for the last vector. The selected columns are disjoint across levels. In the submitted anchored version the fitted span moves by at most $2K/s_0$ and the squared decoding radius $80\varepsilon nkh$ is below $512\varepsilon nkh$. The new proof controls the gain from unreserved noise directly.
6. In the submitted symmetric GOE version the fresh conditional covariance has eigenvalues $1/n$ off the query and $2/n$ along it. The clean projector loss is $2\delta\|P-Q\|_F^2$. After the noise inequality and the substitution $D=2^{24}$, the normalized radius is at most $105/(2D)+30/D^2<1/102400$. Monotonicity and the exact dimension argument cover the complementary ranges. These checks do not infer transcript divergence from empirical simulations.

## File integrity and reproduction

The downloaded ZIP was checked against the public [SHA-256 manifest](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-re03-2026-09-13/SHA256SUMS.txt). These are the observed digests.

| Item | SHA-256 |
| --- | --- |
| Original continuation ZIP | `49d0fd71962ac6c13f738193b9e6d33823205963d4869cd65bf35a709eb30df1` |
| Attributed PDF | `099909a7c7b13214ebadb32ab67608bbb7934aebdd77e87774147f0433392e8d` |
| Informal review | `87cf0e31a9fcf1400b86730f4cb27650bf38450c562d36391f6263cfdce8d8a0` |
| Chen et al. PDF | `b6f1919ea047a34b171d4dfb5c0c90ad2eb7ce2a4eab51362653a21e4a7f4a93` |

The script below checks the pinned archive and all 21 outer and 10 nested manifest entries before running the available checks. The script runs the two checked upstream Python entry points. The local rerun used NumPy 2.5.5. The upstream archive lists NumPy 2.3.5, so this is a separate environment.

```sh
curl -fLsS 'https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/references/holden-re03-2026-09-13/RE03_continuation.original.zip' -o /tmp/re03-source.zip
python experiments/upstream.py /tmp/re03-source.zip /tmp/re03-reproduced
```

[Run output](logs/upstream.txt) · [Five assembly cases](logs/holden-smoke.json) · [Earlier accuracy checks](logs/holden-prior.json). Four smoke cases take the full-data branch, and one uses a diagonal matrix at experimental widths. The **nested earlier** verifier exercises local loss, graph projectors, fixed-query Gaussian divergence, partitions, proof constants and one adaptive exposure policy.

The **outer continuation** lacks `code/verify.py`, `code/verify_two_stage.py`, `code/depth_family.py`, `code/joint_regression.py` and its broader historical reports apart from `results/two_stage.json`. The prior verifier has a similar filename and different scope. We did not reproduce the missing continuation suites or count the archived two-stage report as a fresh run. The new experiments here are independent.
