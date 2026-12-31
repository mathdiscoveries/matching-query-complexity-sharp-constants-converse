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
# Core Definitions for Randomized Matching Query Complexity

Single source of truth for the two matching models (`knownSides`, `c = 1`, and
`unrestricted`, `c = 2`), threshold parameters `kVal` and `AVal`, perfect matchings
on `2n` labeled vertices, adaptive deterministic and randomized edge-query algorithms,
perfect reconstruction and clearing events, expected query cost, and upper-tail
exceedance probabilities. Shared verbatim with `Challenge.lean`.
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

end MatchingQueryComplexity
