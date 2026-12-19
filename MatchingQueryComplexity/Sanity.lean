/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity

import Mathlib.Tactic.NormNum

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`MatchingQueryComplexity.Sanity`)

Provides kernel-bound hypothesis-satisfiability witnesses for all 9 compared theorems
in `Challenge.lean`, together with affirmative and negative tests covering the core
definitions (`Model.c`, `kVal`, `AVal`, `allowedPair`, `edgeAnswer`, `detCost`,
`detCleared`, `clearProbOn`, `reconstructProbOn`, and `expectedCostOn`).
-/

@[expose] public section

namespace MatchingQueryComplexity.Sanity

open MeasureTheory

/-- Trivial zero-query randomized strategy halting immediately with `none`. -/
noncomputable def trivialHaltStrategy (m : Model) (n : ℕ) : RandStrategy m n where
  Coin := Unit
  meas := ⊤
  μ :=
    letI : MeasurableSpace Unit := ⊤
    Measure.dirac ()
  prob :=
    letI : MeasurableSpace Unit := ⊤
    Measure.dirac.isProbabilityMeasure
  strat := fun _ _ => .halt none
  measurable_action := fun _ _ => trivial

private lemma trivialHalt_cost_zero (m : Model) (n : ℕ)
    (ω : (trivialHaltStrategy m n).Coin) (M : Matching m n) :
    detCost ((trivialHaltStrategy m n).strat ω) M = 0 := by
  have h0 : detRun ((trivialHaltStrategy m n).strat ω) M 0 = .halted 0 [] none := rfl
  simpa using detCost_eq_of_halted _ M h0

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- Hypothesis-satisfiability witness for `reconstruction_lower_tail`. -/
theorem reconstruction_lower_tail_nonvacuous :
    ∃ (m : Model) (n t : ℕ) (_ : 1 ≤ n) (R : RandStrategy m n)
      (_ : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
      (_ : (t : ℝ) + (n : ℝ) < AVal m n), True := by
  refine ⟨.knownSides, 2, 0, by omega, trivialHaltStrategy .knownSides 2, ?_, ?_, trivial⟩
  · intro ω M
    rw [trivialHalt_cost_zero _ _ ω M]
    simp
  · dsimp only [AVal, Model.c]
    norm_num

/-- Hypothesis-satisfiability witness for `reconstruction_expected_cost_lower_bound`. -/
theorem reconstruction_expected_cost_lower_bound_nonvacuous :
    ∃ (m : Model) (n : ℕ) (_ : 1 ≤ n) (_ : RandStrategy m n), True :=
  ⟨.knownSides, 2, by omega, trivialHaltStrategy .knownSides 2, trivial⟩

/-- Hypothesis-satisfiability witness for `clearing_lower_tail`. -/
theorem clearing_lower_tail_nonvacuous :
    ∃ (m : Model) (n t : ℕ) (_ : 1 ≤ n) (R : RandStrategy m n)
      (_ : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
      (_ : (t : ℝ) < AVal m n), True := by
  refine ⟨.knownSides, 1, 0, by omega, trivialHaltStrategy .knownSides 1, ?_, ?_, trivial⟩
  · intro ω M
    rw [trivialHalt_cost_zero _ _ ω M]
    simp
  · dsimp only [AVal, Model.c]
    norm_num

/-- Hypothesis-satisfiability witness for `clearing_expected_cost_lower_bound`. -/
theorem clearing_expected_cost_lower_bound_nonvacuous :
    ∃ (m : Model) (n : ℕ) (_ : 1 ≤ n) (_ : RandStrategy m n), True :=
  ⟨.unrestricted, 2, by omega, trivialHaltStrategy .unrestricted 2, trivial⟩

/-- Hypothesis-satisfiability witness for `clearing_upper_bound_exists`. -/
theorem clearing_upper_bound_exists_nonvacuous :
    ∃ (m : Model) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨.knownSides, 2, by omega, trivial⟩

/-- Hypothesis-satisfiability witness for `clearing_optimal_worst_input_expected_cost`. -/
theorem clearing_optimal_worst_input_expected_cost_nonvacuous :
    ∃ (m : Model) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨.unrestricted, 2, by omega, trivial⟩

/-- Hypothesis-satisfiability witness for `worst_case_query_cap_window`. -/
theorem worst_case_query_cap_window_nonvacuous :
    ∃ (m : Model) (s : ℝ) (_ : 0 < s) (_ : s < 1), True :=
  ⟨.knownSides, 1 / 2, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `exponential_decay_below_threshold`. -/
theorem exponential_decay_below_threshold_nonvacuous :
    ∃ (m : Model) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1), True :=
  ⟨.unrestricted, 1 / 2, by norm_num, by norm_num, trivial⟩

/-- Hypothesis-satisfiability witness for `worst_input_expected_cost_tradeoff`. -/
theorem worst_input_expected_cost_tradeoff_nonvacuous :
    ∃ (m : Model) (s : ℝ) (_ : 0 ≤ s) (_ : s ≤ 1) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨.knownSides, 1 / 2, by norm_num, by norm_num, 2, by omega, trivial⟩

/-! ### Affirmative and Negative Definition Tests -/

/-- Affirmative test: `Model.knownSides.c = 1`. -/
theorem sanity_pos_model_c_knownSides : Model.knownSides.c = 1 := rfl

/-- Negative test: `Model.unrestricted.c ≠ 1`. -/
theorem sanity_neg_model_c_unrestricted : Model.unrestricted.c ≠ 1 := by decide

/-- Affirmative test: `kVal .unrestricted 3 = 5`. -/
theorem sanity_pos_kVal_unrestricted : kVal .unrestricted 3 = 5 := rfl

/-- Negative test: `kVal .knownSides 3 ≠ 5`. -/
theorem sanity_neg_kVal_knownSides : kVal .knownSides 3 ≠ 5 := by decide

/-- Affirmative test: `AVal .knownSides 2 = 5 / 2`. -/
theorem sanity_pos_AVal_knownSides : AVal .knownSides 2 = 5 / 2 := by
  dsimp only [AVal, Model.c]
  norm_num

/-- Negative test: `AVal .unrestricted 2 ≠ 5 / 2`. -/
theorem sanity_neg_AVal_unrestricted : AVal .unrestricted 2 ≠ 5 / 2 := by
  dsimp only [AVal, Model.c]
  norm_num

/-- Affirmative test: opposite-side vertices `(0, 2)` are allowed in `knownSides` for `n = 2`. -/
theorem sanity_pos_allowedPair_knownSides :
    allowedPair .knownSides (n := 2) ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by
  decide

/-- Negative test: same-side vertices `(0, 1)` are disallowed in `knownSides` for `n = 2`. -/
theorem sanity_neg_allowedPair_knownSides :
    allowedPair .knownSides (n := 2) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ true := by
  decide

/-- Affirmative test: distinct vertices `(0, 1)` are allowed in `unrestricted` for `n = 2`. -/
theorem sanity_pos_allowedPair_unrestricted :
    allowedPair .unrestricted (n := 2) ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by
  decide

/-- Negative test: a vertex paired with itself is disallowed in `unrestricted`. -/
theorem sanity_neg_allowedPair_self :
    allowedPair .unrestricted (n := 2) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ true := by
  decide

/-- Affirmative test: `edgeAnswer` returns `true` on a matched pair of `defaultMatching`. -/
theorem sanity_pos_edgeAnswer :
    edgeAnswer (defaultMatching .knownSides 1) ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by
  decide

/-- Negative test: `edgeAnswer` does not return `true` on a self-pair. -/
theorem sanity_neg_edgeAnswer :
    edgeAnswer (defaultMatching .knownSides 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ true := by
  decide

/-- Affirmative test: immediate halting has `detCost = 0`. -/
theorem sanity_pos_detCost_halt :
    detCost ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) = 0 :=
  trivialHalt_cost_zero .knownSides 1 () (defaultMatching .knownSides 1)

/-- Negative test: immediate halting never clears a matching for `n = 1`. -/
theorem sanity_neg_detCleared_halt :
    ¬ detCleared ((trivialHaltStrategy .knownSides 1).strat ())
      (defaultMatching .knownSides 1) := by
  intro hclr
  rcases hclr ⟨0, by omega⟩ with ⟨j, q, hq, _⟩
  have h0 : detRun ((trivialHaltStrategy .knownSides 1).strat ())
      (defaultMatching .knownSides 1) 0 = .halted 0 [] none := rfl
  have hnone := detQueryAt_none_of_halted _ _ h0 (Nat.zero_le j)
  rw [hnone] at hq
  exact nomatch hq

/-- Affirmative test: `greedyStrategy` clears `defaultMatching .knownSides 1` with prob `1`. -/
theorem sanity_pos_greedy_clearProbOn :
    clearProbOn (greedyStrategy .knownSides 1) (defaultMatching .knownSides 1) = 1 :=
  greedyStrategy_clearProbOn .knownSides 1 (defaultMatching .knownSides 1)

/-- Negative test: `trivialHaltStrategy` does not achieve reconstruction probability `1`. -/
theorem sanity_neg_trivial_reconstructProbOn :
    reconstructProbOn (trivialHaltStrategy .knownSides 1) (defaultMatching .knownSides 1) ≠ 1 := by
  letI : MeasurableSpace Unit := ⊤
  unfold reconstructProbOn trivialHaltStrategy
  dsimp only
  have hemp : {ω : Unit | detReconstructs (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) (defaultMatching .knownSides 1)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨k, s, h, hrun⟩
    have h0 : detRun (fun _ : List Bool => Action.halt (m := .knownSides) (n := 1) none)
        (defaultMatching .knownSides 1) 0 = .halted 0 [] none := rfl
    have hmono := detRun_halted_mono _ _ h0 k (Nat.zero_le k)
    rw [hrun] at hmono
    cases hmono
  change (Measure.dirac () {ω : Unit | detReconstructs (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) (defaultMatching .knownSides 1)}).toReal ≠ 1
  rw [hemp]
  simp

/-- Affirmative test: `greedyStrategy` has exact expected cost `A_2 = 3` in `unrestricted`. -/
theorem sanity_pos_greedy_expectedCostOn :
    expectedCostOn (greedyStrategy .unrestricted 2) (defaultMatching .unrestricted 2) =
      ENNReal.ofReal 3 := by
  rw [greedyStrategy_expectedCostOn]
  congr 1
  dsimp only [AVal, Model.c]
  norm_num

/-- Affirmative test: `Action.halt none` is a valid `Action .knownSides 1`. -/
theorem sanity_pos_action_halt :
    (Action.halt (m := .knownSides) (n := 1) none : Action .knownSides 1) = Action.halt none :=
  rfl

/-- Negative test: `Action.query` is distinct from `Action.halt`. -/
theorem sanity_neg_action_query_ne_halt :
    (Action.query (m := .knownSides) (n := 1) ⟨0, by omega⟩ ⟨1, by omega⟩ :
      Action .knownSides 1) ≠ Action.halt none := by
  intro h
  cases h

/-- Affirmative test: `RunState.running []` is a valid `RunState .knownSides 1`. -/
theorem sanity_pos_runState_running :
    (RunState.running (m := .knownSides) (n := 1) [] : RunState .knownSides 1) =
      RunState.running [] :=
  rfl

/-- Negative test: `RunState.running` is distinct from `RunState.halted`. -/
theorem sanity_neg_runState_running_ne_halted :
    (RunState.running (m := .knownSides) (n := 1) [] : RunState .knownSides 1) ≠
      RunState.halted 0 [] none := by
  intro h
  cases h

/-- Affirmative test: `detRun` of `trivialHaltStrategy` halts at step `0` with `none`. -/
theorem sanity_pos_detRun_halt :
    detRun ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) 0 =
      .halted 0 [] none :=
  rfl

/-- Negative test: `detRun` of `trivialHaltStrategy` is not running at step `0`. -/
theorem sanity_neg_detRun_halt :
    detRun ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) 0 ≠
      .running [] := by
  intro h
  cases h

/-- Affirmative test: `detQueryAt` of `trivialHaltStrategy` returns `none` at step `0`. -/
theorem sanity_pos_detQueryAt_halt :
    detQueryAt ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) 0 =
      none :=
  rfl

/-- Negative test: `detQueryAt` of `trivialHaltStrategy` does not issue a query at step `0`. -/
theorem sanity_neg_detQueryAt_halt :
    detQueryAt ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) 0 ≠
      some (⟨0, by omega⟩, ⟨1, by omega⟩) := by
  intro h
  cases h

/-- Negative test: immediate halting does not incur `detCost = 1`. -/
theorem sanity_neg_detCost_halt :
    detCost ((trivialHaltStrategy .knownSides 1).strat ()) (defaultMatching .knownSides 1) ≠ 1 := by
  rw [sanity_pos_detCost_halt]
  simp

/-- Affirmative test: `greedyDet` clears `defaultMatching .knownSides 1`. -/
theorem sanity_pos_detCleared_greedy :
    detCleared (greedyDet ((fun _ => Equiv.refl _) : GreedyCoin .knownSides 1))
      (defaultMatching .knownSides 1) :=
  greedyDet_cleared (defaultMatching .knownSides 1) (fun _ => Equiv.refl _)

/-- Affirmative test: `greedyDet` reconstructs `defaultMatching .knownSides 1`. -/
theorem sanity_pos_detReconstructs_greedy :
    detReconstructs (greedyDet ((fun _ => Equiv.refl _) : GreedyCoin .knownSides 1))
      (defaultMatching .knownSides 1) :=
  greedyDet_reconstructs (defaultMatching .knownSides 1) (fun _ => Equiv.refl _)

private lemma trivialHalt_not_detReconstructs (M : Matching .knownSides 1) :
    ¬ detReconstructs ((trivialHaltStrategy .knownSides 1).strat ()) M := by
  rintro ⟨k, s, h, hrun⟩
  have h0 : detRun ((trivialHaltStrategy .knownSides 1).strat ()) M 0 = .halted 0 [] none := rfl
  have hmono := detRun_halted_mono _ _ h0 k (Nat.zero_le k)
  rw [hrun] at hmono
  cases hmono

private lemma trivialHalt_not_detCleared (M : Matching .knownSides 1) :
    ¬ detCleared ((trivialHaltStrategy .knownSides 1).strat ()) M := by
  intro hclr
  rcases hclr ⟨0, by omega⟩ with ⟨j, q, hq, _⟩
  have h0 : detRun ((trivialHaltStrategy .knownSides 1).strat ()) M 0 = .halted 0 [] none := rfl
  have hnone := detQueryAt_none_of_halted _ _ h0 (Nat.zero_le j)
  rw [hnone] at hq
  exact nomatch hq

/-- Negative test: immediate halting fails to reconstruct `defaultMatching .knownSides 1`. -/
theorem sanity_neg_detReconstructs_halt :
    ¬ detReconstructs ((trivialHaltStrategy .knownSides 1).strat ())
      (defaultMatching .knownSides 1) :=
  trivialHalt_not_detReconstructs (defaultMatching .knownSides 1)

/-- Affirmative test: `greedyStrategy` reconstructs `defaultMatching .knownSides 1` with prob `1`. -/
theorem sanity_pos_greedy_reconstructProbOn :
    reconstructProbOn (greedyStrategy .knownSides 1) (defaultMatching .knownSides 1) = 1 :=
  greedyStrategy_reconstructProbOn .knownSides 1 (defaultMatching .knownSides 1)

private lemma trivialHalt_clearProbOn_zero (M : Matching .knownSides 1) :
    clearProbOn (trivialHaltStrategy .knownSides 1) M = 0 := by
  letI : MeasurableSpace Unit := ⊤
  unfold clearProbOn trivialHaltStrategy
  dsimp only
  have hemp : {ω : Unit | detCleared (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact trivialHalt_not_detCleared M
  change (Measure.dirac () {ω : Unit | detCleared (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M}).toReal = 0
  rw [hemp]
  simp

private lemma trivialHalt_reconstructProbOn_zero (M : Matching .knownSides 1) :
    reconstructProbOn (trivialHaltStrategy .knownSides 1) M = 0 := by
  letI : MeasurableSpace Unit := ⊤
  unfold reconstructProbOn trivialHaltStrategy
  dsimp only
  have hemp : {ω : Unit | detReconstructs (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact trivialHalt_not_detReconstructs M
  change (Measure.dirac () {ω : Unit | detReconstructs (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M}).toReal = 0
  rw [hemp]
  simp

private lemma trivialHalt_expectedCostOn_zero (M : Matching .knownSides 1) :
    expectedCostOn (trivialHaltStrategy .knownSides 1) M = 0 := by
  letI : MeasurableSpace Unit := ⊤
  unfold expectedCostOn trivialHaltStrategy
  dsimp only
  have hc : detCost (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M = 0 :=
    trivialHalt_cost_zero .knownSides 1 () M
  change (∫⁻ _ : Unit, detCost (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) M ∂Measure.dirac ()) = 0
  simp [hc]

/-- Negative test: `trivialHaltStrategy` does not clear `defaultMatching .knownSides 1` with prob `1`. -/
theorem sanity_neg_trivial_clearProbOn :
    clearProbOn (trivialHaltStrategy .knownSides 1) (defaultMatching .knownSides 1) ≠ 1 := by
  rw [trivialHalt_clearProbOn_zero]
  norm_num

/-- Negative test: `trivialHaltStrategy` does not incur expected cost `1`. -/
theorem sanity_neg_trivial_expectedCostOn :
    expectedCostOn (trivialHaltStrategy .knownSides 1) (defaultMatching .knownSides 1) ≠ 1 := by
  rw [trivialHalt_expectedCostOn_zero]
  simp

/-- Affirmative test: `trivialHaltStrategy` has zero probability of exceeding cost `0`. -/
theorem sanity_pos_trivial_exceedProbOn :
    exceedProbOn (trivialHaltStrategy .knownSides 1) (defaultMatching .knownSides 1) 0 = 0 := by
  letI : MeasurableSpace Unit := ⊤
  unfold exceedProbOn trivialHaltStrategy
  dsimp only
  have hc : ∀ ω : Unit, detCost (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) (defaultMatching .knownSides 1) = 0 :=
    fun ω => trivialHalt_cost_zero .knownSides 1 ω (defaultMatching .knownSides 1)
  have hemp : {ω : Unit | ENNReal.ofReal 0 < detCost (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) (defaultMatching .knownSides 1)} = ∅ := by
    ext ω
    simp [hc ω]
  change (Measure.dirac () {ω : Unit | ENNReal.ofReal 0 < detCost (fun _ : List Bool =>
      Action.halt (m := .knownSides) (n := 1) none) (defaultMatching .knownSides 1)}).toReal = 0
  rw [hemp]
  simp

/-- Negative test: `trivialHaltStrategy` does not exceed cost `0` with probability `1`. -/
theorem sanity_neg_trivial_exceedProbOn :
    exceedProbOn (trivialHaltStrategy .knownSides 1) (defaultMatching .knownSides 1) 0 ≠ 1 := by
  rw [sanity_pos_trivial_exceedProbOn]
  norm_num

/-- Affirmative test: `greedyStrategy` achieves uniform reconstruction probability `1`. -/
theorem sanity_pos_uniformReconstructProb_greedy :
    uniformReconstructProb (greedyStrategy .knownSides 1) = 1 := by
  unfold uniformReconstructProb
  have hpos : 0 < Fintype.card (Matching .knownSides 1) :=
    Fintype.card_pos_iff.mpr ⟨defaultMatching .knownSides 1⟩
  have hne : (Fintype.card (Matching .knownSides 1) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  simp [greedyStrategy_reconstructProbOn, div_self hne]

/-- Negative test: `trivialHaltStrategy` does not achieve uniform reconstruction probability `1`. -/
theorem sanity_neg_uniformReconstructProb_trivial :
    uniformReconstructProb (trivialHaltStrategy .knownSides 1) ≠ 1 := by
  unfold uniformReconstructProb
  simp [trivialHalt_reconstructProbOn_zero]

/-- Affirmative test: `greedyStrategy` achieves uniform clearing probability `1`. -/
theorem sanity_pos_uniformClearProb_greedy :
    uniformClearProb (greedyStrategy .knownSides 1) = 1 := by
  unfold uniformClearProb
  have hpos : 0 < Fintype.card (Matching .knownSides 1) :=
    Fintype.card_pos_iff.mpr ⟨defaultMatching .knownSides 1⟩
  have hne : (Fintype.card (Matching .knownSides 1) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  simp [greedyStrategy_clearProbOn, div_self hne]

/-- Negative test: `trivialHaltStrategy` does not achieve uniform clearing probability `1`. -/
theorem sanity_neg_uniformClearProb_trivial :
    uniformClearProb (trivialHaltStrategy .knownSides 1) ≠ 1 := by
  unfold uniformClearProb
  simp [trivialHalt_clearProbOn_zero]

/-- Affirmative test: `greedyStrategy` has uniform expected cost `1` at `n = 1`. -/
theorem sanity_pos_uniformExpectedCost_greedy :
    uniformExpectedCost (greedyStrategy .knownSides 1) = 1 := by
  unfold uniformExpectedCost
  have hpos : 0 < Fintype.card (Matching .knownSides 1) :=
    Fintype.card_pos_iff.mpr ⟨defaultMatching .knownSides 1⟩
  have hne0 : (Fintype.card (Matching .knownSides 1) : ENNReal) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  have htop : (Fintype.card (Matching .knownSides 1) : ENNReal) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hA : AVal .knownSides 1 = 1 := by
    dsimp only [AVal, Model.c]
    norm_num
  simp only [greedyStrategy_expectedCostOn, hA, ENNReal.ofReal_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_eq_mul_inv, ENNReal.mul_inv_cancel hne0 htop]

/-- Negative test: `trivialHaltStrategy` does not have uniform expected cost `1`. -/
theorem sanity_neg_uniformExpectedCost_trivial :
    uniformExpectedCost (trivialHaltStrategy .knownSides 1) ≠ 1 := by
  unfold uniformExpectedCost
  simp [trivialHalt_expectedCostOn_zero]

end MatchingQueryComplexity.Sanity
