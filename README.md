# Sharp constants for randomized matching reconstruction (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

For `n >= 1`, consider identifying a uniformly hidden perfect matching `M` on `2n` labeled vertices using adaptive yes/no edge queries asking whether two given vertices are paired (no labels returned, no memory bound), in either the known-sides bipartite model (`c = 1`, `K_{n,n}`) or the unrestricted model (`c = 2`, `K_{2n}`). Setting `k_r = 1 + c (r - 1)` and `A_r = sum_{i=1}^r (k_i + 1) / 2 = r + c r (r - 1) / 4`, this standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) package formalizes all 9 compared theorems and corollaries unconditionally with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Prior Work & Scope Boundary

The `Theta(n^2)` randomized query-complexity order is **prior work**:
- N. S. Mande, S. Sanyal, and V. Zamaraev, *Complexity of learning matchings and half graphs via edge queries*, [arXiv:2507.03151v2](https://arxiv.org/abs/2507.03151) (Theorem 1.1 and Section 3.2), proved `R(M_n) = Theta(n^2)` in the known-sides (given-bipartition) model; the same `Theta(n^2)` order transfers immediately to unrestricted pairings by running on the bipartite subfamily (answering same-side queries negatively) and using the `binom(2n, 2)` trivial upper bound.
- A. Chakrabarti and Yining Chen, *Time-Space Tradeoffs for the Memory Game*, [arXiv:1712.01330v2](https://arxiv.org/abs/1712.01330) (Theorem 2 and Section 5), proved the deterministic `Omega(n^2)` bound for equality-only MEMORY queries and conjectured that every randomized strategy with such queries needs `Omega(n^2)` of them up to polylogarithmic factors (printed there with a tilde over the `Omega`), that is, that Theorem 2 extends to the randomized case.
- O. Marchal, *Locks and keys: How fast can you open several locks with too many keys?*, [arXiv:1509.00844v1](https://arxiv.org/abs/1509.00844) (Section 3, Eqs. (3.2) and (3.5), Section 7), analyzed the one-lock-at-a-time greedy strategy for `N = n` locks and keys (our `c = 1` clearing model), computed its exact mean `n(n+3)/4` and variance `n(2n+5)(n-1)/72`, and asked whether such strategies minimize expected trials (settled for `N = n` by `clearing_expected_cost_lower_bound` with `c = 1` and clearing probability `1`, together with `clearing_upper_bound_exists`).

Related equivalence-class sorting and same-cluster partition-learning work (where unrestricted hidden matchings correspond to class size `2`):
- W. E. Devanny, M. T. Goodrich, and K. Jetviroj, *Parallel Equivalence Class Sorting: Algorithms, Lower Bounds, and Distribution-Based Analysis*, [arXiv:1605.03643v1](https://arxiv.org/abs/1605.03643) (Theorem 5, `Omega(n^2/f)` comparisons for `n` elements in classes of uniform size `f`).
- A. Mazumdar and B. Saha, *Query Complexity of Clustering with Side Information*, [arXiv:1706.07719v1](https://arxiv.org/abs/1706.07719) (without side information, Lemma 1 gives an `Omega(k^2)` lower bound for randomized adaptive same-cluster queries on `k` pairs as `k` grows, at any fixed error probability below `1`. Theorem 2 gives a bound that depends on the side information).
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
| 7 | `MatchingQueryComplexity.worst_case_query_cap_window` | Least worst-case query cap for reconstructing every input with probability at least `s` lies in `(c/4) n^2 +/- C n^{3/2}`, for fixed `s in (0, 1)` |
| 8 | `MatchingQueryComplexity.exponential_decay_below_threshold` | For fixed `eps in (0, 1)`, exponential uniform-input decay `<= exp(-alpha n)` for query caps `t <= (1 - eps)(c/4) n^2` and all `n >= N_0`, with `alpha > 0` and `N_0` depending on `eps` and the model |
| 9 | `MatchingQueryComplexity.worst_input_expected_cost_tradeoff` | Worst-input expected-cost tradeoff `s (c/4) n^2 + O(n)` for `s in [0, 1]` |

## Module Layout

- `Challenge.lean` — standalone specification (verbatim copy of the definitions in `MatchingQueryComplexity/Defs.lean` plus the 9 theorem stubs).
- `Solution.lean` — re-exports `MatchingQueryComplexity`.
- `MatchingQueryComplexity/Defs.lean` — models, matchings, adaptive deterministic and randomized strategies, and probability/cost definitions.
- `MatchingQueryComplexity/Analytics.lean` — algebraic identities for `k_r`, `A_r`, exponential chord bound, rate-function bound, and sub-Gaussian hyperbolic-cosine inequality.
- `MatchingQueryComplexity/ResidualGraph.lean` — transcript-driven residual graph, 4-cycle switching injection (`switch_inequality`), potential `F = A_r - d/2`, one-step drift bound, and one-step conditional MGF bound.
- `MatchingQueryComplexity/LowerBounds.lean` — fiber equivalence, supermartingale MGF induction, `appendVerify` reconstruction-to-clearing reduction, measurability, and `lintegral` averaging over arbitrary probability spaces.
- `MatchingQueryComplexity/UpperBounds.lean` — deterministic-pivot randomized greedy strategy, exact stage-by-stage trace, permutation marginal averaging, product MGF upper tail, truncated greedy strategy, and mixed strategy.
- `MatchingQueryComplexity/Corollaries.lean` — exact clearing optimum, `O(n^{3/2})` transition-window bounds, exponential decay below threshold, and expected-cost tradeoff.
- `MatchingQueryComplexity/Verify.lean` — `#print axioms` verification of 157 explicitly listed declarations (the 9 proved library theorems corresponding to the `Challenge.lean` statements selected by `comparator.json`, and 148 supporting declarations; excluding `Sanity.lean` and unqueried internal helpers).
- `MatchingQueryComplexity/Sanity.lean` — hypothesis-satisfiability witnesses for all 9 compared theorems plus affirmative and negative definition tests.

## Building & Checking

```bash
lake build
lake env lean MatchingQueryComplexity/Verify.lean
```

## Prior Work and Antecedents

- Xizhi Liu, Sayan Mukherjee, "Tight query complexity bounds for learning graph partitions" ([arXiv:2112.07897](https://arxiv.org/abs/2112.07897)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
