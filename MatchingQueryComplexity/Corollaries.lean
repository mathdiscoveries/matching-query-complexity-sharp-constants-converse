/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity.UpperBounds
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries: Exact Clearing Optimum, `O(n^{3/2})` Window, Strong Converse, and Tradeoff

Derives the four remaining compared theorems of `Challenge.lean` from the finite-`n`
lower bounds (`LowerBounds.lean`) and the randomized greedy / truncated / mixed upper
bounds (`UpperBounds.lean`):
1. `clearing_optimal_worst_input_expected_cost`
2. `worst_case_query_cap_window`
3. `exponential_decay_below_threshold`
4. `worst_input_expected_cost_tradeoff`
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators ENNReal
open MeasureTheory

/-! ## 1. Helper Lemmas -/

private lemma exists_ge_of_avg_ge {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ENNReal) (c : ℝ)
    (havg : ENNReal.ofReal c ≤ (∑ a : α, f a) / (Fintype.card α : ENNReal)) :
    ∃ a : α, ENNReal.ofReal c ≤ f a := by
  by_contra hall
  have hlt : ∀ a : α, f a < ENNReal.ofReal c := by
    intro a
    exact lt_of_not_ge fun hge => hall ⟨a, hge⟩
  have hne_top : ∀ a : α, f a ≠ ⊤ := fun a => ne_of_lt (lt_of_lt_of_le (hlt a) ENNReal.ofReal_lt_top.le)
  have hc_pos : 0 < c := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    have h0 : (0 : ENNReal) < ENNReal.ofReal c := lt_of_le_of_lt zero_le (hlt a₀)
    exact ENNReal.ofReal_pos.mp h0
  have hltR : ∀ a : α, (f a).toReal < c := by
    intro a
    have h1 := (ENNReal.toReal_lt_toReal (hne_top a) ENNReal.ofReal_ne_top).mpr (hlt a)
    rwa [ENNReal.toReal_ofReal (le_of_lt hc_pos)] at h1
  have hsum_lt : ∑ a : α, (f a).toReal < (Fintype.card α : ℝ) * c := by
    calc ∑ a : α, (f a).toReal
        < ∑ _a : α, c :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hltR a
      _ = (Fintype.card α : ℝ) * c := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
  have hcardR : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hcard_pos
  have hsum_eq : ∑ a : α, f a = ENNReal.ofReal (∑ a : α, (f a).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_toReal (hne_top a)).symm
  rw [hsum_eq, ← ENNReal.ofReal_natCast (Fintype.card α), ← ENNReal.ofReal_div_of_pos hcardR] at havg
  have hdiv_ge : c ≤ (∑ a : α, (f a).toReal) / (Fintype.card α : ℝ) := by
    have := (ENNReal.ofReal_le_ofReal_iff (div_nonneg
      (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg) (le_of_lt hcardR))).mp havg
    exact this
  have hsum_ge : (Fintype.card α : ℝ) * c ≤ ∑ a : α, (f a).toReal := by
    have := (le_div_iff₀ hcardR).mp hdiv_ge
    linarith
  linarith

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [h32, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [rpow_three_halves_eq_mul_sqrt hx, mul_pow, Real.sq_sqrt (le_of_lt hx)]
  ring

private lemma le_rpow_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  rw [rpow_three_halves_eq_mul_sqrt hnpos]
  have hsqrt1 : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  nlinarith

/-! ## 2. Exact Clearing-Model Optimum at Success Probability `1` -/

/-- **Exact clearing-model optimum at success probability `1` (`Challenge.lean` theorem 6).** -/
theorem clearing_optimal_worst_input_expected_cost (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    (∀ R : RandStrategy m n,
      (∀ M : Matching m n, clearProbOn R M = 1) →
      ∃ M : Matching m n, ENNReal.ofReal (AVal m n) ≤ expectedCostOn R M) ∧
    (∃ R : RandStrategy m n,
      (∀ M : Matching m n, clearProbOn R M = 1) ∧
      (∀ M : Matching m n, expectedCostOn R M = ENNReal.ofReal (AVal m n))) := by
  constructor
  · intro R hclr
    haveI : Nonempty (Matching m n) := Matching.nonempty m n
    have hcard_pos : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by
      exact_mod_cast Matching.card_pos m n
    have hunif : uniformClearProb R = 1 := by
      unfold uniformClearProb
      simp only [hclr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self (ne_of_gt hcard_pos)
    have hlb := clearing_expected_cost_lower_bound m n hn R
    rw [hunif, one_mul] at hlb
    exact exists_ge_of_avg_ge (expectedCostOn R) (AVal m n) hlb
  · exact ⟨greedyStrategy m n, greedyStrategy_clearProbOn m n, greedyStrategy_expectedCostOn m n⟩

/-! ## 3. Sharp Leading Constant and `O(n^{3/2})` Transition-Window Upper Bound -/

/-- **Sharp leading constant and `O(n^{3/2})` transition window (`Challenge.lean` theorem 7).** -/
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
  let c₁ : ℝ := Real.sqrt (2 * Real.log (1 / s))
  let c₂ : ℝ := Real.sqrt (2 * Real.log (1 / (1 - s)))
  let C : ℝ := c₁ + c₂ + 2
  have hc1_nn : 0 ≤ c₁ := Real.sqrt_nonneg _
  have hc2_nn : 0 ≤ c₂ := Real.sqrt_nonneg _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hn32_ge : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := le_rpow_three_halves hn
  have hn32_nn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := le_trans (le_of_lt hnpos) hn32_ge
  have hApos : 0 < AVal m n := AVal_pos m hn
  have h2nA_le : 2 * (n : ℝ) * AVal m n ≤ 2 * (n : ℝ) ^ 3 := two_mul_n_mul_AVal_le m hn
  constructor
  · -- Lower bound on any worst-case query cap `t` achieving success `≥ s`.
    intro t R hcap hsucc
    have hcard_pos : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by
      exact_mod_cast Matching.card_pos m n
    have hunif : s ≤ uniformReconstructProb R := by
      unfold uniformReconstructProb
      rw [le_div_iff₀ hcard_pos]
      calc s * (Fintype.card (Matching m n) : ℝ)
          = ∑ _M : Matching m n, s := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ M : Matching m n, reconstructProbOn R M :=
            Finset.sum_le_sum fun M _ => hsucc M
    by_cases htn : (t : ℝ) + (n : ℝ) < AVal m n
    · have htail := le_trans hunif (reconstruction_lower_tail m n t hn R hcap htn)
      have hlog := Real.log_le_log hs0 htail
      rw [Real.log_exp] at hlog
      have hlog_inv : -Real.log s = Real.log (1 / s) := by
        rw [Real.log_div one_ne_zero (ne_of_gt hs0), Real.log_one, zero_sub]
      have hlog_nn : 0 ≤ Real.log (1 / s) :=
        Real.log_nonneg ((one_le_div hs0).mpr (le_of_lt hs1))
      have h2nA_pos : 0 < 2 * (n : ℝ) * AVal m n := by positivity
      have hsq_le : (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 ≤
          (c₁ * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        have hmul : (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 ≤
            2 * (n : ℝ) * AVal m n * Real.log (1 / s) := by
          have h1 : (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n) ≤
              Real.log (1 / s) := by
            rw [neg_div] at hlog
            linarith [hlog, hlog_inv]
          rw [mul_comm (2 * (n : ℝ) * AVal m n) (Real.log (1 / s))]
          exact (div_le_iff₀ h2nA_pos).mp h1
        have h2 : 2 * (n : ℝ) * AVal m n * Real.log (1 / s) ≤
            (2 * Real.log (1 / s)) * (n : ℝ) ^ 3 := by
          nlinarith
        have h3 : (c₁ * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (2 * Real.log (1 / s)) * (n : ℝ) ^ 3 := by
          rw [mul_pow, Real.sq_sqrt (by linarith), rpow_three_halves_sq hnpos]
        linarith
      have hdiff_le : AVal m n - (t : ℝ) - (n : ℝ) ≤ c₁ * (n : ℝ) ^ (3 / 2 : ℝ) := by
        have hnn_rhs : 0 ≤ c₁ * (n : ℝ) ^ (3 / 2 : ℝ) := mul_nonneg hc1_nn hn32_nn
        nlinarith
      have hlead := AVal_ge_lead m n
      dsimp only [C]
      nlinarith
    · have hge : AVal m n ≤ (t : ℝ) + (n : ℝ) := not_lt.mp htn
      have hlead := AVal_ge_lead m n
      dsimp only [C]
      nlinarith
  · -- Upper bound via truncated randomized greedy strategy.
    have h1s_pos : 0 < 1 - s := by linarith
    have hlog2_nn : 0 ≤ Real.log (1 / (1 - s)) :=
      Real.log_nonneg ((one_le_div h1s_pos).mpr (by linarith))
    let u : ℝ := Real.sqrt (2 * (n : ℝ) * AVal m n * Real.log (1 / (1 - s)))
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_le : u ≤ c₂ * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : u ^ 2 ≤ (c₂ * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by linarith),
          rpow_three_halves_sq hnpos]
        nlinarith
      have hnn_rhs : 0 ≤ c₂ * (n : ℝ) ^ (3 / 2 : ℝ) := mul_nonneg hc2_nn hn32_nn
      nlinarith
    let t : ℕ := Nat.ceil (AVal m n + u)
    have ht_ge : AVal m n + u ≤ (t : ℝ) := Nat.le_ceil _
    have ht_le : (t : ℝ) ≤ AVal m n + u + 1 := by
      have hlt := Nat.ceil_lt_add_one (a := AVal m n + u) (by linarith)
      linarith
    have hex_le : ∀ M : Matching m n, exceedProbOn (greedyStrategy m n) M (t : ℝ) ≤ 1 - s := by
      intro M
      have hmono : exceedProbOn (greedyStrategy m n) M (t : ℝ) ≤
          exceedProbOn (greedyStrategy m n) M (AVal m n + u) := by
        letI : MeasurableSpace (GreedyCoin m n) := ⊤
        letI := greedyMeasure_isProbability m n
        unfold exceedProbOn
        change ((greedyMeasure m n)
          {ω : GreedyCoin m n | ENNReal.ofReal (t : ℝ) < detCost (greedyDet ω) M}).toReal ≤
          ((greedyMeasure m n)
            {ω : GreedyCoin m n | ENNReal.ofReal (AVal m n + u) < detCost (greedyDet ω) M}).toReal
        apply ENNReal.toReal_mono (measure_ne_top (greedyMeasure m n) _)
        apply measure_mono (μ := greedyMeasure m n)
        intro ω hω
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht_ge) hω
      have htail := greedyStrategy_exceedProbOn m n hn M hu_nn
      have h2nA_pos : 0 < 2 * (n : ℝ) * AVal m n := by positivity
      have hu_sq : u ^ 2 = 2 * (n : ℝ) * AVal m n * Real.log (1 / (1 - s)) :=
        Real.sq_sqrt (by positivity)
      have hexp_eq : Real.exp (- u ^ 2 / (2 * (n : ℝ) * AVal m n)) = 1 - s := by
        rw [hu_sq]
        have hsimp : -(2 * (n : ℝ) * AVal m n * Real.log (1 / (1 - s))) /
            (2 * (n : ℝ) * AVal m n) = Real.log (1 - s) := by
          rw [Real.log_div one_ne_zero (ne_of_gt h1s_pos), Real.log_one, zero_sub]
          field_simp [ne_of_gt h2nA_pos]
        rw [hsimp, Real.exp_log h1s_pos]
      linarith
    refine ⟨t, truncatedGreedyStrategy m n t, truncatedGreedyStrategy_cap m n t, ?_, ?_, ?_⟩
    · have hAle := AVal_le_lead_add_n m n
      dsimp only [C]
      nlinarith
    · intro M
      linarith [hex_le M, (truncatedGreedyStrategy_success_ge m n t M).1]
    · intro M
      linarith [hex_le M, (truncatedGreedyStrategy_success_ge m n t M).2]

/-! ## 4. Exponential Strong Converse Below the Leading Constant -/

/-- **Exponential decay below the leading constant (`Challenge.lean` theorem 8).** -/
theorem exponential_decay_below_threshold (m : Model) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (α : ℝ) (N₀ : ℕ), 0 < α ∧ 1 ≤ N₀ ∧
      ∀ (n t : ℕ), N₀ ≤ n →
        (t : ℝ) ≤ (1 - ε) * ((m.c : ℝ) * (n : ℝ) ^ 2 / 4) →
        ∀ R : RandStrategy m n,
          (∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal)) →
          uniformReconstructProb R ≤ Real.exp (- α * (n : ℝ)) := by
  let α : ℝ := ε ^ 2 * (m.c : ℝ) ^ 2 / 128
  let N₀ : ℕ := Nat.ceil (2 / ε) + 1
  have hc_pos : (0 : ℝ) < (m.c : ℝ) := m.c_real_pos
  have hα_pos : 0 < α := by positivity
  have hN0_ge : 1 ≤ N₀ := by omega
  refine ⟨α, N₀, hα_pos, hN0_ge, fun n t hnN ht R hcap => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN0_ge hnN
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hεn : 2 ≤ ε * (n : ℝ) := by
    have hceil : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / ε) : ℝ) ≤ (n : ℝ) := by
      have : Nat.ceil (2 / ε) ≤ n := by omega
      exact_mod_cast this
    have h2 : 2 / ε ≤ (n : ℝ) := le_trans hceil hle
    rw [mul_comm]
    exact (div_le_iff₀ hε0).mp h2
  have hgap : ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2 ≤ AVal m n - (t : ℝ) - (n : ℝ) := by
    have hA_sub : AVal m n - (n : ℝ) = (m.c : ℝ) * (n : ℝ) ^ 2 / 4 - (m.c : ℝ) * (n : ℝ) / 4 := by
      unfold AVal
      ring
    have hcn_nn : 0 ≤ (m.c : ℝ) * (n : ℝ) := by positivity
    have hmul : 2 * ((m.c : ℝ) * (n : ℝ)) ≤ (ε * (n : ℝ)) * ((m.c : ℝ) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hεn hcn_nn
    have hring : (ε * (n : ℝ)) * ((m.c : ℝ) * (n : ℝ)) = ε * (m.c : ℝ) * (n : ℝ) ^ 2 := by ring
    have hht : (t : ℝ) ≤ (m.c : ℝ) * (n : ℝ) ^ 2 / 4 - ε * (m.c : ℝ) * (n : ℝ) ^ 2 / 4 := by
      linarith [show (1 - ε) * ((m.c : ℝ) * (n : ℝ) ^ 2 / 4) =
        (m.c : ℝ) * (n : ℝ) ^ 2 / 4 - ε * (m.c : ℝ) * (n : ℝ) ^ 2 / 4 by ring]
    linarith
  have hgap_pos : 0 < ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2 := by positivity
  have htn : (t : ℝ) + (n : ℝ) < AVal m n := by linarith
  have htail := reconstruction_lower_tail m n t hn1 R hcap htn
  refine le_trans htail (Real.exp_le_exp.mpr ?_)
  have h2nA_pos : 0 < 2 * (n : ℝ) * AVal m n := by
    have := AVal_pos m hn1
    positivity
  have h2nA_le : 2 * (n : ℝ) * AVal m n ≤ 2 * (n : ℝ) ^ 3 := two_mul_n_mul_AVal_le m hn1
  have hsq : (ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2) ^ 2 ≤ (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 := by
    nlinarith
  have hdiv : (ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) ^ 3) ≤
      (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n) := by
    calc (ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) ^ 3)
        ≤ (ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) * AVal m n) :=
          div_le_div_of_nonneg_left (sq_nonneg _) h2nA_pos h2nA_le
      _ ≤ (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n) :=
          div_le_div_of_nonneg_right hsq (le_of_lt h2nA_pos)
  have hlhs_eq : (ε * (m.c : ℝ) / 8 * (n : ℝ) ^ 2) ^ 2 / (2 * (n : ℝ) ^ 3) = α * (n : ℝ) := by
    dsimp only [α]
    field_simp [ne_of_gt hnpos]
    ring
  rw [neg_div]
  linarith

/-! ## 5. Worst-Input Expected-Cost Tradeoff `s (c/4) n^2 + O(n)` -/

/-- **Worst-input expected-cost tradeoff (`Challenge.lean` theorem 9).** -/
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
  constructor
  · intro R hsucc
    haveI : Nonempty (Matching m n) := Matching.nonempty m n
    have hcard_pos : 0 < Fintype.card (Matching m n) := Matching.card_pos m n
    have hcardR : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by exact_mod_cast hcard_pos
    have hcard_ne0 : (Fintype.card (Matching m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hcard_pos
    have hcard_top : (Fintype.card (Matching m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hunif : s ≤ uniformReconstructProb R := by
      unfold uniformReconstructProb
      rw [le_div_iff₀ hcardR]
      calc s * (Fintype.card (Matching m n) : ℝ)
          = ∑ _M : Matching m n, s := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ M : Matching m n, reconstructProbOn R M :=
            Finset.sum_le_sum fun M _ => hsucc M
    have hlb := le_trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hunif (le_of_lt (AVal_pos m hn))))
      (reconstruction_expected_cost_lower_bound m n hn R)
    have havg : ENNReal.ofReal (s * AVal m n) ≤
        (∑ M : Matching m n, (expectedCostOn R M + (n : ENNReal))) /
          (Fintype.card (Matching m n) : ENNReal) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [ENNReal.add_div, mul_comm (Fintype.card (Matching m n) : ENNReal) (n : ENNReal),
        ENNReal.mul_div_cancel_right hcard_ne0 hcard_top]
      exact hlb
    rcases exists_ge_of_avg_ge (fun M => expectedCostOn R M + (n : ENNReal))
        (s * AVal m n) havg with ⟨M, hM⟩
    refine ⟨M, hM, le_trans ?_ hM⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (AVal_ge_lead m n) hs0)
  · refine ⟨mixedStrategy m n hs0 hs1, ?_, mixedStrategy_expectedCostOn m n hs0 hs1, ?_⟩
    · intro M
      rw [mixedStrategy_reconstructProbOn m n hs0 hs1 M]
    · intro M
      rw [mixedStrategy_expectedCostOn m n hs0 hs1 M]
      apply ENNReal.ofReal_le_ofReal
      have hAle := AVal_le_lead_add_n m n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

end MatchingQueryComplexity
