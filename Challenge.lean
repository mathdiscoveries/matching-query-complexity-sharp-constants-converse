/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Palomar Challenge: Sharp Leading Constants, `O(n^{3/2})` Transition Window, and Exponential Strong Converse for Matching Query Complexity

Definitions verbatim as in `MatchingQueryComplexity/Defs.lean`; nine compared
theorems matched by `Solution.lean` via `comparator.json`:
1. `reconstruction_lower_tail`
2. `reconstruction_expected_cost_lower_bound`
3. `clearing_lower_tail`
4. `clearing_expected_cost_lower_bound`
5. `clearing_upper_bound_exists`
6. `clearing_optimal_worst_input_expected_cost`
7. `worst_case_query_cap_window`
8. `exponential_decay_below_threshold`
9. `worst_input_expected_cost_tradeoff`
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators ENNReal
open MeasureTheory

/-- Matching input model: `knownSides` (`c = 1`, bipartite `K_{n,n}`) or
`unrestricted` (`c = 2`, arbitrary perfect matchings of `K_{2n}`). -/
inductive Model where
  | knownSides
  | unrestricted
  deriving DecidableEq, Repr

/-- Model parameter `c`: `1` for known sides, `2` for unrestricted pairings. -/
def Model.c : Model → ℕ
  | .knownSides => 1
  | .unrestricted => 2

/-- Number of potential mates `k_r = 1 + c (r - 1)` of an active vertex when `r ≥ 1`
pairs remain active (`k_r = r` for known sides, `k_r = 2r - 1` for unrestricted). -/
def kVal (m : Model) (r : ℕ) : ℕ :=
  1 + m.c * (r - 1)

/-- Exact clearing threshold `A_r = ∑_{i=1}^r (k_i + 1) / 2 = r + c r (r - 1) / 4`. -/
noncomputable def AVal (m : Model) (r : ℕ) : ℝ :=
  (r : ℝ) + (m.c : ℝ) * (r : ℝ) * ((r : ℝ) - 1) / 4

/-- Allowed vertex pairs on `Fin (2 * n)`: opposite halves `{0, ..., n-1}` vs
`{n, ..., 2n-1}` for `knownSides`, or any distinct pair for `unrestricted`. -/
def allowedPair (m : Model) {n : ℕ} (x y : Fin (2 * n)) : Bool :=
  match m with
  | .knownSides => decide (x.val < n) != decide (y.val < n)
  | .unrestricted => decide (x ≠ y)

/-- A perfect matching on `2n` labeled vertices in model `m`, represented as an
involution `f : Fin (2 * n) → Fin (2 * n)` pairing only allowed pairs. -/
abbrev Matching (m : Model) (n : ℕ) :=
  { f : Fin (2 * n) → Fin (2 * n) //
    (∀ x, f (f x) = x) ∧ ∀ x, allowedPair m x (f x) = true }

/-- Adaptive action after observing a Boolean answer transcript: query whether two
vertices `(x, y)` are paired, or halt with an optional matching guess. -/
inductive Action (m : Model) (n : ℕ) where
  | query (x y : Fin (2 * n))
  | halt (out : Option (Matching m n))

/-- A deterministic adaptive query strategy maps the yes/no answer history to the
next action. -/
abbrev DetStrategy (m : Model) (n : ℕ) := List Bool → Action m n

/-- Execution state after at most `k` steps: still running with answer history `hist`
of length `k`, or halted after `steps ≤ k` queries with output `out`. -/
inductive RunState (m : Model) (n : ℕ) where
  | running (hist : List Bool)
  | halted (steps : ℕ) (hist : List Bool) (out : Option (Matching m n))

/-- Yes/no edge-query oracle answer on hidden matching `M`: `true` iff `x` and `y`
are paired in `M`. -/
def edgeAnswer {m : Model} {n : ℕ} (M : Matching m n) (x y : Fin (2 * n)) : Bool :=
  decide (M.1 x = y)

/-- Execute deterministic strategy `S` on hidden matching `M` for at most `k` steps. -/
def detRun {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ℕ → RunState m n
  | 0 =>
    match S [] with
    | .halt out => .halted 0 [] out
    | .query _ _ => .running []
  | k + 1 =>
    match detRun S M k with
    | .halted s h out => .halted s h out
    | .running h =>
      match S h with
      | .halt out => .halted k h out
      | .query x y =>
        let h' := h ++ [edgeAnswer M x y]
        match S h' with
        | .halt out => .halted (k + 1) h' out
        | .query _ _ => .running h'

/-- The `(j + 1)`-th query issued by `S` on `M` (0-indexed), or `none` if `S` has
already halted before step `j`. -/
def detQueryAt {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) (j : ℕ) :
    Option (Fin (2 * n) × Fin (2 * n)) :=
  match detRun S M j with
  | .halted _ _ _ => none
  | .running h =>
    match S h with
    | .halt _ => none
    | .query x y => some (x, y)

/-- Total query cost of deterministic strategy `S` on `M` in `ℝ≥0∞` (`⊤` if `S`
never halts). -/
noncomputable def detCost {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ENNReal :=
  ∑' j : ℕ, if (detQueryAt S M j).isSome then (1 : ENNReal) else 0

/-- `S` perfectly reconstructs `M`: it halts after finitely many queries and outputs
`some M`. -/
def detReconstructs {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) : Prop :=
  ∃ k s h, detRun S M k = .halted s h (some M)

/-- `S` clears `M`: every true edge `{x, M(x)}` receives a positive (`yes`) query at some
finite step `j` (even if `S` continues querying indefinitely rather than halting). -/
def detCleared {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) : Prop :=
  ∀ x : Fin (2 * n), ∃ j : ℕ, ∃ q : Fin (2 * n) × Fin (2 * n),
    detQueryAt S M j = some q ∧
      ((q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x))

/-- A randomized adaptive strategy consists of an arbitrary probability space `(Coin, μ)`
and a family of deterministic strategies `strat : Coin → DetStrategy m n` whose choice
of action at every transcript is measurable. -/
structure RandStrategy (m : Model) (n : ℕ) where
  Coin : Type
  [meas : MeasurableSpace Coin]
  μ : Measure Coin
  [prob : IsProbabilityMeasure μ]
  strat : Coin → DetStrategy m n
  measurable_action : ∀ (h : List Bool) (a : Action m n),
    MeasurableSet {ω : Coin | strat ω h = a}

/-- Probability that `R` perfectly reconstructs a fixed matching `M`. -/
noncomputable def reconstructProbOn {m : Model} {n : ℕ}
    (R : RandStrategy m n) (M : Matching m n) : ℝ :=
  (R.μ {ω | detReconstructs (R.strat ω) M}).toReal

/-- Uniform-input probability of perfect reconstruction. -/
noncomputable def uniformReconstructProb {m : Model} {n : ℕ}
    (R : RandStrategy m n) : ℝ :=
  (∑ M : Matching m n, reconstructProbOn R M) / (Fintype.card (Matching m n) : ℝ)

/-- Probability that `R` clears a fixed matching `M`. -/
noncomputable def clearProbOn {m : Model} {n : ℕ}
    (R : RandStrategy m n) (M : Matching m n) : ℝ :=
  (R.μ {ω | detCleared (R.strat ω) M}).toReal

/-- Uniform-input probability of clearing the hidden matching. -/
noncomputable def uniformClearProb {m : Model} {n : ℕ}
    (R : RandStrategy m n) : ℝ :=
  (∑ M : Matching m n, clearProbOn R M) / (Fintype.card (Matching m n) : ℝ)

/-- Expected query cost of `R` on a fixed matching `M` (in `ℝ≥0∞`). -/
noncomputable def expectedCostOn {m : Model} {n : ℕ}
    (R : RandStrategy m n) (M : Matching m n) : ENNReal :=
  ∫⁻ ω, detCost (R.strat ω) M ∂R.μ

/-- Uniform-input expected query cost of `R` (in `ℝ≥0∞`). -/
noncomputable def uniformExpectedCost {m : Model} {n : ℕ}
    (R : RandStrategy m n) : ENNReal :=
  (∑ M : Matching m n, expectedCostOn R M) / (Fintype.card (Matching m n) : ENNReal)

/-- On a fixed matching `M`, the probability that cost strictly exceeds `max x 0`.
For `x ≥ 0` this is `Pr[cost(R, M) > x]`. -/
noncomputable def exceedProbOn {m : Model} {n : ℕ}
    (R : RandStrategy m n) (M : Matching m n) (x : ℝ) : ℝ :=
  (R.μ {ω | ENNReal.ofReal x < detCost (R.strat ω) M}).toReal

/-- Exponential strong converse (reconstruction model): on a uniform hidden perfect
matching, every randomized algorithm making at most `t` queries with `t + n < A_n`
achieves perfect-reconstruction probability at most
`exp(-(A_n - t - n)^2 / (2 n A_n))`. -/
theorem reconstruction_lower_tail (m : Model) (n t : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n)
    (hcap : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
    (ht : (t : ℝ) + (n : ℝ) < AVal m n) :
    uniformReconstructProb R ≤
      Real.exp (- (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  sorry

/-- Expected-cost lower bound (reconstruction model): every randomized procedure
achieving uniform-input reconstruction probability `s = uniformReconstructProb R`
satisfies `s A_n ≤ E[cost] + n` in `ℝ≥0∞` (i.e. `E[cost] ≥ s A_n - n`). -/
theorem reconstruction_expected_cost_lower_bound (m : Model) (n : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n) :
    ENNReal.ofReal (uniformReconstructProb R * AVal m n) ≤
      uniformExpectedCost R + (n : ENNReal) := by
  sorry

/-- Exponential strong converse (clearing model): on a uniform hidden perfect
matching, every randomized algorithm making at most `t` queries with `t < A_n`
clears every pair with probability at most `exp(-(A_n - t)^2 / (2 n A_n))`. -/
theorem clearing_lower_tail (m : Model) (n t : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n)
    (hcap : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
    (ht : (t : ℝ) < AVal m n) :
    uniformClearProb R ≤
      Real.exp (- (AVal m n - (t : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  sorry

/-- Expected-cost lower bound (clearing model): every randomized procedure satisfies
`uniformClearProb R * A_n ≤ E[cost]` in `ℝ≥0∞`. -/
theorem clearing_expected_cost_lower_bound (m : Model) (n : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n) :
    ENNReal.ofReal (uniformClearProb R * AVal m n) ≤ uniformExpectedCost R := by
  sorry

/-- Matching randomized upper bound: for every `n ≥ 1` and model `m`, there exists
a randomized algorithm that clears and reconstructs every input matching with
probability `1`, exact expected query cost `A_n`, and upper-tail exceedance probability
at most `exp(-u^2 / (2 n A_n))` and `exp(-u^2 / (2 n (A_n + u)))` for all `u ≥ 0`. -/
theorem clearing_upper_bound_exists (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : RandStrategy m n,
      (∀ M : Matching m n, clearProbOn R M = 1) ∧
      (∀ M : Matching m n, reconstructProbOn R M = 1) ∧
      (∀ M : Matching m n, expectedCostOn R M = ENNReal.ofReal (AVal m n)) ∧
      (∀ M : Matching m n, ∀ u : ℝ, 0 ≤ u →
        exceedProbOn R M (AVal m n + u) ≤
          Real.exp (- u ^ 2 / (2 * (n : ℝ) * AVal m n)) ∧
        exceedProbOn R M (AVal m n + u) ≤
          Real.exp (- u ^ 2 / (2 * (n : ℝ) * (AVal m n + u)))) := by
  sorry

/-- Exact clearing-model optimum at success probability `1`: for every `n ≥ 1` and
model `m`, every randomized algorithm clearing every input with probability `1`
incurs expected cost at least `A_n` on some input, and there exists a randomized
algorithm clearing every input with probability `1` and exact expected cost `A_n`. -/
theorem clearing_optimal_worst_input_expected_cost (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    (∀ R : RandStrategy m n,
      (∀ M : Matching m n, clearProbOn R M = 1) →
      ∃ M : Matching m n, ENNReal.ofReal (AVal m n) ≤ expectedCostOn R M) ∧
    (∃ R : RandStrategy m n,
      (∀ M : Matching m n, clearProbOn R M = 1) ∧
      (∀ M : Matching m n, expectedCostOn R M = ENNReal.ofReal (AVal m n))) := by
  sorry

/-- Sharp leading constant and `O(n^{3/2})` transition-window upper bound: for every
fixed success requirement `s ∈ (0, 1)` and model `m`, there exists `C > 0` such that
for all `n ≥ 1`, any randomized algorithm achieving reconstruction probability `≥ s`
on every input within worst-case query cap `t` requires `t ≥ (c/4) n^2 - C n^{3/2}`,
and conversely there exists a randomized algorithm with worst-case query cap
`t ≤ (c/4) n^2 + C n^{3/2}` achieving both reconstruction and clearing probability
at least `s` on every input. -/
theorem worst_case_query_cap_window (m : Model) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ (t : ℕ) (R : RandStrategy m n),
        (∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal)) →
        (∀ M : Matching m n, s ≤ reconstructProbOn R M) →
        (m.c : ℝ) * (n : ℝ) ^ 2 / 4 - C * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (t : ℝ)) ∧
      (∃ (t : ℕ) (R : RandStrategy m n),
        (∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal)) ∧
        (t : ℝ) ≤ (m.c : ℝ) * (n : ℝ) ^ 2 / 4 + C * (n : ℝ) ^ (3 / 2 : ℝ) ∧
        (∀ M : Matching m n, s ≤ reconstructProbOn R M) ∧
        (∀ M : Matching m n, s ≤ clearProbOn R M)) := by
  sorry

/-- Exponential decay below the leading constant: for every fixed fraction `ε ∈ (0, 1)`
and model `m`, there exist `α > 0` and `N₀ ≥ 1` such that for all `n ≥ N₀` and every
randomized algorithm making at most `t ≤ (1 - ε) (c/4) n^2` queries, the uniform-input
perfect-reconstruction probability is at most `exp(-α n)`. -/
theorem exponential_decay_below_threshold (m : Model) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (α : ℝ) (N₀ : ℕ), 0 < α ∧ 1 ≤ N₀ ∧
      ∀ (n t : ℕ), N₀ ≤ n →
        (t : ℝ) ≤ (1 - ε) * ((m.c : ℝ) * (n : ℝ) ^ 2 / 4) →
        ∀ R : RandStrategy m n,
          (∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal)) →
          uniformReconstructProb R ≤ Real.exp (- α * (n : ℝ)) := by
  sorry

/-- Worst-input expected-cost tradeoff `s (c/4) n^2 + O(n)`: for every `s ∈ [0, 1]`,
model `m`, and `n ≥ 1`, every randomized algorithm achieving reconstruction probability
at least `s` on every input incurs expected cost satisfying `s A_n ≤ E[cost] + n` and
`s (c/4) n^2 ≤ E[cost] + n` on some input, and conversely there exists a randomized
algorithm achieving reconstruction probability at least `s` and expected cost
`s A_n ≤ s (c/4) n^2 + n` on every input. -/
theorem worst_input_expected_cost_tradeoff (m : Model) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (∀ R : RandStrategy m n,
      (∀ M : Matching m n, s ≤ reconstructProbOn R M) →
      ∃ M : Matching m n,
        ENNReal.ofReal (s * AVal m n) ≤ expectedCostOn R M + (n : ENNReal) ∧
        ENNReal.ofReal (s * ((m.c : ℝ) * (n : ℝ) ^ 2 / 4)) ≤
          expectedCostOn R M + (n : ENNReal)) ∧
    (∃ R : RandStrategy m n,
      (∀ M : Matching m n, s ≤ reconstructProbOn R M) ∧
      (∀ M : Matching m n, expectedCostOn R M = ENNReal.ofReal (s * AVal m n)) ∧
      (∀ M : Matching m n,
        expectedCostOn R M ≤
          ENNReal.ofReal (s * ((m.c : ℝ) * (n : ℝ) ^ 2 / 4) + (n : ℝ)))) := by
  sorry

end MatchingQueryComplexity
