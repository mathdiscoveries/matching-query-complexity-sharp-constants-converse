/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity

/-!
# Palomar Solution: Sharp Leading Constants, `O(n^{3/2})` Transition Window, and Exponential Strong Converse for Matching Query Complexity

Re-exports all specification definitions from `MatchingQueryComplexity.Defs` and all
nine unconditionally proved compared theorems matching `Challenge.lean` and
`comparator.json`:
1. `MatchingQueryComplexity.reconstruction_lower_tail`
2. `MatchingQueryComplexity.reconstruction_expected_cost_lower_bound`
3. `MatchingQueryComplexity.clearing_lower_tail`
4. `MatchingQueryComplexity.clearing_expected_cost_lower_bound`
5. `MatchingQueryComplexity.clearing_upper_bound_exists`
6. `MatchingQueryComplexity.clearing_optimal_worst_input_expected_cost`
7. `MatchingQueryComplexity.worst_case_query_cap_window`
8. `MatchingQueryComplexity.exponential_decay_below_threshold`
9. `MatchingQueryComplexity.worst_input_expected_cost_tradeoff`
-/
