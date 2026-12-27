# Sharp Leading Constants, `O(n^{3/2})` Transition Window, and Exponential Strong Converse for Randomized Matching Reconstruction (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

For `n >= 1`, consider identifying a uniformly hidden perfect matching `M` on `2n` labeled vertices using adaptive yes/no edge queries asking whether two given vertices are paired (no labels returned, no memory bound), in either the known-sides bipartite model (`c = 1`, `K_{n,n}`) or the unrestricted model (`c = 2`, `K_{2n}`). Setting `k_r = 1 + c (r - 1)` and `A_r = sum_{i=1}^r (k_i + 1) / 2 = r + c r (r - 1) / 4`, this standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) package formalizes all 9 compared theorems and corollaries unconditionally with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Prior Work & Scope Boundary

The `Theta(n^2)` randomized query-complexity order is **prior work**:
- N. S. Mande, S. Sanyal, and V. Zamaraev, *Complexity of learning matchings and half graphs via edge queries*, [arXiv:2507.03151v2](https://arxiv.org/abs/2507.03151) (Theorem 1.1 and Section 3.2), proved `R(M_n) = Theta(n^2)` in the known-sides (given-bipartition) model; the same `Theta(n^2)` order transfers immediately to unrestricted pairings by running on the bipartite subfamily (answering same-side queries negatively) and using the `binom(2n, 2)` trivial upper bound.
- A. Chakrabarti and Yining Chen, *Time-Space Tradeoffs for the Memory Game*, [arXiv:1712.01330v2](https://arxiv.org/abs/1712.01330) (Theorem 2 and Section 5), proved the deterministic `Omega(n^2)` bound for equality-only MEMORY queries and conjectured its randomized extension.
- O. Marchal, *Locks and keys: How fast can you open several locks with too many keys?*, [arXiv:1509.00844v1](https://arxiv.org/abs/1509.00844) (Section 3, Eqs. (3.2) and (3.5), Section 7), analyzed the one-lock-at-a-time greedy strategy for `N = n` locks and keys (our `c = 1` clearing model), computed its exact mean `n(n+3)/4` and variance `n(2n+5)(n-1)/72`, and asked whether such strategies minimize expected trials (settled for `N = n` by `clearing_optimal_worst_input_expected_cost` with `c = 1`).

Related equivalence-class sorting and same-cluster partition-learning background (where unrestricted hidden matchings correspond to class size `2`):
- W. E. Devanny, M. T. Goodrich, and K. Jetviroj, *Parallel Equivalence Class Sorting: Algorithms, Lower Bounds, and Distribution-Based Analysis*, [arXiv:1605.03643v1](https://arxiv.org/abs/1605.03643) (Theorem 5, `Omega(n^2/f)` comparisons for uniform class size `f`).
- A. Mazumdar and B. Saha, *Query Complexity of Clustering with Side Information*, [arXiv:1706.07719v1](https://arxiv.org/abs/1706.07719) (Lemma 1 and Theorem 2, randomized adaptive `Omega(nk)` same-cluster lower bounds for equal-size clusters without optimizing constants).
- Q. Lutz, É. de Panafieu, A. Scott, and M. Stein, *Active clustering for labeling training data*, [arXiv:2110.14521v1](https://arxiv.org/abs/2110.14521) (average-case optimal chordal algorithms over uniformly random set partitions).
- H. Black, A. Mazumdar, and B. Saha, *Learning Partitions with Optimal Query and Round Complexities*, [arXiv:2505.05009v1](https://arxiv.org/abs/2505.05009) (deterministic round/query tradeoffs for `k`-partition learning with pairwise same-set queries).
- D. Chakrabarty, A. Dudeja, and D. Saulpic, *Randomized Algorithms for Learning Partitions with Near Optimal Query Complexity in Constant Rounds*, [arXiv:2608.02176v1](https://arxiv.org/abs/2608.02176) (randomized constant-round tradeoffs for hidden partitions under PAIR queries).

This formalization establishes only the sharp leading constants (`(1/4) n^2` for known sides, `(1/2) n^2` for unrestricted pairings), the exact clearing-model optimum `A_n`, the `O(n^{3/2})` upper bound on the transition-window width (no matching `Omega(n^{3/2})` lower bound on optimal window width is proved here), the `s (c/4) n^2 + O(n)` expected-cost tradeoff, and the exponential strong converse.

## Compared Theorems (`Challenge.lean`, `Solution.lean`, `comparator.json`)

| # | Declaration | Statement |
|---|---|---|
| 1 | `MatchingQueryComplexity.reconstruction_lower_tail` | Exponential strong converse `<= exp(-(A_n - t - n)^2 / (2 n A_n))` for `t + n < A_n` |
| 2 | `MatchingQueryComplexity.reconstruction_expected_cost_lower_bound` | Uniform expected-cost lower bound `s A_n <= E[cost] + n` |
| 3 | `MatchingQueryComplexity.clearing_lower_tail` | Clearing-model strong converse `<= exp(-(A_n - t)^2 / (2 n A_n))` for `t < A_n` |
| 4 | `MatchingQueryComplexity.clearing_expected_cost_lower_bound` | Clearing-model expected-cost lower bound `s A_n <= E[cost]` |
| 5 | `MatchingQueryComplexity.clearing_upper_bound_exists` | Single randomized clearing strategy with exact mean `A_n` and sub-Gaussian upper tail |
| 6 | `MatchingQueryComplexity.clearing_optimal_worst_input_expected_cost` | Exact worst-input clearing optimum `A_n` at success probability `1` |
| 7 | `MatchingQueryComplexity.worst_case_query_cap_window` | Worst-case query cap in `(c/4) n^2 +/- C n^{3/2}` for fixed `s in (0, 1)` |
| 8 | `MatchingQueryComplexity.exponential_decay_below_threshold` | Exponential uniform-input decay `<= exp(-alpha n)` below `(1 - eps)(c/4) n^2` |
| 9 | `MatchingQueryComplexity.worst_input_expected_cost_tradeoff` | Worst-input expected-cost tradeoff `s (c/4) n^2 + O(n)` for `s in [0, 1]` |

## Module Layout

- `Challenge.lean` — standalone specification (verbatim copy of `MatchingQueryComplexity/Defs.lean` plus the 9 theorem stubs).
- `Solution.lean` — re-exports `MatchingQueryComplexity`.
- `MatchingQueryComplexity/Defs.lean` — models, matchings, adaptive deterministic and randomized strategies, and probability/cost definitions.
- `MatchingQueryComplexity/Analytics.lean` — algebraic identities for `k_r`, `A_r`, exponential chord bound, rate-function bound, and sub-Gaussian hyperbolic-cosine inequality.
- `MatchingQueryComplexity/ResidualGraph.lean` — transcript-driven residual graph, 4-cycle switching injection (`switch_inequality`), potential `F = A_r - d/2`, one-step drift bound, and one-step conditional MGF bound.
- `MatchingQueryComplexity/LowerBounds.lean` — fiber equivalence, supermartingale MGF induction, `appendVerify` reconstruction-to-clearing reduction, measurability, and `lintegral` averaging over arbitrary probability spaces.
- `MatchingQueryComplexity/UpperBounds.lean` — deterministic-pivot randomized greedy strategy, exact stage-by-stage trace, permutation marginal averaging, product MGF upper tail, truncated greedy strategy, and mixed strategy.
- `MatchingQueryComplexity/Corollaries.lean` — exact clearing optimum, `O(n^{3/2})` transition-window bounds, exponential decay below threshold, and expected-cost tradeoff.
- `MatchingQueryComplexity/Verify.lean` — `#print axioms` verification of 157 explicitly listed declarations (9 compared theorems and 148 supporting declarations; excluding `Sanity.lean` and unqueried internal helpers).
- `MatchingQueryComplexity/Sanity.lean` — hypothesis-satisfiability witnesses for all 9 compared theorems plus affirmative and negative definition tests.

## Building & Checking

```bash
lake build
lake env lean MatchingQueryComplexity/Verify.lean
```

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.

## Prior Work and Antecedents

- Xizhi Liu, Sayan Mukherjee, "Tight query complexity bounds for learning graph partitions" ([arXiv:2112.07897](https://arxiv.org/abs/2112.07897)).
