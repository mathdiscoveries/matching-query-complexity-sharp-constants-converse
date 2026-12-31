/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Algebraic Bounds for Matching Query Complexity

Self-contained elementary proofs of the algebraic identities for `k_r` and `A_r`,
the exponential chord inequality on `[0, 1]`, the lower-tail rate bound
`-log v - 1 + v ≥ (1 - v)^2 / 2` for `0 < v ≤ 1`, the symmetric hyperbolic-cosine
sub-Gaussian bound `(e^x + e^{-x}) / 2 ≤ e^{x^2 / 2}`, the uniform MGF bound, and the
bounds `c n^2 / 4 ≤ A_n ≤ c n^2 / 4 + n` and, for `n ≥ 1`, `2 n A_n ≤ 2 n^3`, from which
`Corollaries.lean` derives the `O(n^{3/2})` transition window.
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators

lemma Model.c_pos (m : Model) : 0 < m.c := by
  cases m <;> decide

lemma Model.c_le_two (m : Model) : m.c ≤ 2 := by
  cases m <;> decide

lemma Model.c_real_pos (m : Model) : (0 : ℝ) < (m.c : ℝ) := by
  exact_mod_cast m.c_pos

lemma Model.c_real_le_two (m : Model) : (m.c : ℝ) ≤ 2 := by
  exact_mod_cast m.c_le_two

lemma kVal_pos (m : Model) (r : ℕ) : 0 < kVal m r := by
  unfold kVal
  omega

lemma kVal_succ (m : Model) (r : ℕ) : kVal m (r + 1) = 1 + m.c * r := by
  simp [kVal]

lemma kVal_knownSides {r : ℕ} (hr : 1 ≤ r) : kVal .knownSides r = r := by
  dsimp only [kVal, Model.c]
  omega

lemma kVal_unrestricted {r : ℕ} (hr : 1 ≤ r) : kVal .unrestricted r = 2 * r - 1 := by
  dsimp only [kVal, Model.c]
  omega

lemma AVal_zero (m : Model) : AVal m 0 = 0 := by
  simp [AVal]

lemma AVal_succ (m : Model) (r : ℕ) :
    AVal m (r + 1) - AVal m r = ((kVal m (r + 1) : ℝ) + 1) / 2 := by
  unfold AVal kVal
  push_cast
  ring

lemma AVal_sub_pred (m : Model) {r : ℕ} (hr : 1 ≤ r) :
    AVal m r - AVal m (r - 1) = ((kVal m r : ℝ) + 1) / 2 := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simpa using AVal_succ m r'

lemma AVal_eq_sum (m : Model) (r : ℕ) :
    AVal m r = ∑ i ∈ Finset.Icc 1 r, ((kVal m i : ℝ) + 1) / 2 := by
  induction r with
  | zero =>
    simp [AVal_zero]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : k + 1 ∉ Finset.Icc 1 k := by
      simp
    rw [hIcc, Finset.sum_insert hmem, ← ih]
    linarith [AVal_succ m k]

lemma AVal_pos (m : Model) {n : ℕ} (hn : 1 ≤ n) : 0 < AVal m n := by
  unfold AVal
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ (m.c : ℝ) := by exact_mod_cast Nat.zero_le m.c
  have hterm : 0 ≤ (m.c : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / 4 := by
    have : 0 ≤ (n : ℝ) - 1 := by linarith
    positivity
  linarith

lemma AVal_ge_lead (m : Model) (n : ℕ) :
    (m.c : ℝ) * (n : ℝ) ^ 2 / 4 ≤ AVal m n := by
  unfold AVal
  have hc : (m.c : ℝ) ≤ 2 := m.c_real_le_two
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

lemma AVal_le_lead_add_n (m : Model) (n : ℕ) :
    AVal m n ≤ (m.c : ℝ) * (n : ℝ) ^ 2 / 4 + (n : ℝ) := by
  unfold AVal
  have hc : (0 : ℝ) ≤ (m.c : ℝ) := Nat.cast_nonneg m.c
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

lemma two_mul_n_mul_AVal_le (m : Model) {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * AVal m n ≤ 2 * (n : ℝ) ^ 3 := by
  unfold AVal
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : (m.c : ℝ) ≤ 2 := m.c_real_le_two
  have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have h1 : (m.c : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by nlinarith
    nlinarith
  nlinarith

lemma half_kVal_succ_le_n (m : Model) {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((kVal m r : ℝ) + 1) / 2 ≤ (n : ℝ) := by
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  cases m with
  | knownSides =>
    rw [kVal_knownSides hr1]
    linarith
  | unrestricted =>
    rw [kVal_unrestricted hr1]
    have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    rw [hcast]
    linarith

lemma kr_sq_bound (m : Model) {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ((kVal m r : ℝ) - 1) ^ 2 / 4 ≤ (n : ℝ) * (((kVal m r : ℝ) + 1) / 2) := by
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
  cases m with
  | knownSides =>
    rw [kVal_knownSides hr1]
    nlinarith
  | unrestricted =>
    rw [kVal_unrestricted hr1]
    have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
    rw [hcast]
    nlinarith

/-- Chord bound for `Real.exp` on `[0, 1]`: for `l ≥ 0` and `y ∈ [0, 1]`,
`exp (l * y) ≤ 1 + (exp l - 1) * y`. -/
lemma exp_chord_bound {l y : ℝ} (hl : 0 ≤ l) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (l * y) ≤ 1 + (Real.exp l - 1) * y := by
  rcases hl.eq_or_lt with rfl | hlpos
  · simp
  let φ : ℝ → ℝ := fun t => 1 + (Real.exp l - 1) * t - Real.exp (l * t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((Real.exp l - 1) - l * Real.exp (l * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + (Real.exp l - 1) * s) (Real.exp l - 1) t := by
      convert ((hasDerivAt_id' t).const_mul (Real.exp l - 1)).const_add (1 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (l * s)) (Real.exp (l * t) * l) t := by
      have hm : HasDerivAt (fun s : ℝ => l * s) l t := by
        convert (hasDerivAt_id' t).const_mul l using 1
        ring
      exact hm.exp
    convert h1.sub h2 using 1
    ring
  have hratio_ge : 1 ≤ (Real.exp l - 1) / l := by
    rw [one_le_div hlpos]
    linarith [Real.add_one_le_exp l]
  have hratio_pos : 0 < (Real.exp l - 1) / l := lt_of_lt_of_le zero_lt_one hratio_ge
  have hratio_le : (Real.exp l - 1) / l ≤ Real.exp l := by
    rw [div_le_iff₀ hlpos]
    have hneg : 1 - l ≤ Real.exp (-l) := by linarith [Real.add_one_le_exp (-l)]
    have hmul : (1 - l) * Real.exp l ≤ Real.exp (-l) * Real.exp l :=
      mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos l))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  let y0 : ℝ := Real.log ((Real.exp l - 1) / l) / l
  have hy0_nonneg : 0 ≤ y0 := div_nonneg (Real.log_nonneg hratio_ge) (le_of_lt hlpos)
  have hy0_le_one : y0 ≤ 1 := by
    rw [div_le_one hlpos]
    calc Real.log ((Real.exp l - 1) / l) ≤ Real.log (Real.exp l) :=
          Real.log_le_log hratio_pos hratio_le
      _ = l := Real.log_exp l
  have hcrit : l * Real.exp (l * y0) = Real.exp l - 1 := by
    have hly0 : l * y0 = Real.log ((Real.exp l - 1) / l) := by
      dsimp only [y0]
      field_simp [ne_of_gt hlpos]
    rw [hly0, Real.exp_log hratio_pos]
    field_simp [ne_of_gt hlpos]
  have hφ_nonneg : 0 ≤ φ y := by
    by_cases hy : y ≤ y0
    · have hmono : MonotoneOn φ (Set.Icc 0 y0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y0) ?_ ?_ ?_
        · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem := interior_subset ht
          rw [(hderiv t).deriv]
          have hexp : Real.exp (l * t) ≤ Real.exp (l * y0) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.2 (le_of_lt hlpos))
          have hmul : l * Real.exp (l * t) ≤ l * Real.exp (l * y0) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt hlpos)
          linarith
      have h0 : φ 0 ≤ φ y := hmono ⟨le_rfl, hy0_nonneg⟩ ⟨hy0, hy⟩ hy0
      have hφ0 : φ 0 = 0 := by simp [φ]
      linarith
    · have hy : y0 < y := not_le.mp hy
      have hmono : MonotoneOn (fun t => -φ t) (Set.Icc y0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc y0 1) ?_ ?_ ?_
        · exact fun t _ => (hderiv t).neg.continuousAt.continuousWithinAt
        · exact fun t _ => (hderiv t).neg.differentiableAt.differentiableWithinAt
        · intro t ht
          have hmem := interior_subset ht
          have hnegd : HasDerivAt (fun s => -φ s) (-(Real.exp l - 1 - l * Real.exp (l * t))) t :=
            (hderiv t).neg
          rw [hnegd.deriv]
          have hexp : Real.exp (l * y0) ≤ Real.exp (l * t) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem.1 (le_of_lt hlpos))
          have hmul : l * Real.exp (l * y0) ≤ l * Real.exp (l * t) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt hlpos)
          linarith
      have h1 : -φ y ≤ -φ 1 := hmono ⟨le_of_lt hy, hy1⟩ ⟨hy0_le_one, le_rfl⟩ hy1
      have hφ1 : φ 1 = 0 := by simp [φ]
      linarith
  dsimp only [φ] at hφ_nonneg
  linarith

/-- Lower-tail rate-function inequality: for `0 < v ≤ 1`,
`(1 - v)^2 / 2 ≤ -log v - 1 + v`. -/
lemma neg_log_rate_bound {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    (1 - v) ^ 2 / 2 ≤ -Real.log v - 1 + v := by
  let g : ℝ → ℝ := fun t => Real.log t + 1 - t + (1 - t) ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc v 1, HasDerivAt g (t⁻¹ - 1 - (1 - t)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hv0 ht.1
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt htpos)
    have hlin : HasDerivAt (fun s : ℝ => Real.log s + 1 - s) (t⁻¹ - 1) t :=
      (hlog.add_const (1 : ℝ)).sub (hasDerivAt_id' t)
    have hsq : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hp : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
        hsub.pow 2
      convert hp.div_const 2 using 1
      ring
    convert hlin.add hsq using 1
  have hmono : MonotoneOn g (Set.Icc v 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have htpos : 0 < t := lt_of_lt_of_le hv0 hmem.1
      have hrew : t⁻¹ - 1 - (1 - t) = (1 - t) ^ 2 / t := by
        field_simp [ne_of_gt htpos]
      rw [hrew]
      exact div_nonneg (sq_nonneg _) (le_of_lt htpos)
  have hle : g v ≤ g 1 := hmono ⟨le_rfl, hv1⟩ ⟨hv1, le_rfl⟩ hv1
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at hle
  dsimp only [g] at hle
  linarith

/-- Lower-tail exponent simplification after setting `l = log (A / m)` for `0 < m < A`. -/
lemma lower_tail_exponent_bound {n m A : ℝ} (hn : 0 < n) (hm : 0 < m) (hmA : m < A) :
    Real.exp ((m / n) * (Real.exp (Real.log (A / m)) - 1) - (Real.log (A / m) / n) * A) ≤
      Real.exp (- (A - m) ^ 2 / (2 * n * A)) := by
  have hA : 0 < A := lt_trans hm hmA
  have hAm_pos : 0 < A / m := div_pos hA hm
  have hv0 : 0 < m / A := div_pos hm hA
  have hv1 : m / A ≤ 1 := (div_le_one hA).mpr (le_of_lt hmA)
  have hrate := neg_log_rate_bound hv0 hv1
  have hlog_inv : Real.log (A / m) = -Real.log (m / A) := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hm), Real.log_div (ne_of_gt hm) (ne_of_gt hA)]
    ring
  rw [Real.exp_log hAm_pos, hlog_inv]
  apply Real.exp_le_exp.mpr
  have h1 : (m / n) * (A / m - 1) - (-Real.log (m / A) / n) * A =
      -(A / n) * (-Real.log (m / A) - 1 + m / A) := by
    field_simp [ne_of_gt hn, ne_of_gt hm, ne_of_gt hA]
    ring
  have h2 : -(A / n) * ((1 - m / A) ^ 2 / 2) = -(A - m) ^ 2 / (2 * n * A) := by
    field_simp [ne_of_gt hn, ne_of_gt hA]
  rw [h1, ← h2]
  have hAn : 0 ≤ A / n := div_nonneg (le_of_lt hA) (le_of_lt hn)
  nlinarith

/-- Sub-Gaussian hyperbolic cosine inequality: `(e^x + e^{-x}) / 2 ≤ e^{x^2 / 2}` for all `x`. -/
lemma half_exp_add_exp_neg_le (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (by linarith)
      simpa [add_comm, neg_sq] using this
  intro y hy
  let h : ℝ → ℝ := fun t => (1 + t) - (1 - t) * Real.exp (2 * t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (1 - (1 - 2 * t) * Real.exp (2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (Real.exp (2 * t) * 2) t := by
      have hm : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1
        ring
      exact hm.exp
    convert h1.sub (h2.mul h3) using 1
    ring
  have hh_mono : MonotoneOn h (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hh_deriv t).deriv]
      have hle : 1 - 2 * t ≤ Real.exp (-2 * t) := by linarith [Real.add_one_le_exp (-2 * t)]
      have hmul : (1 - 2 * t) * Real.exp (2 * t) ≤ Real.exp (-2 * t) * Real.exp (2 * t) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      have hzero : -2 * t + 2 * t = 0 := by ring
      rw [hzero, Real.exp_zero] at hmul
      linarith
  have hh_nonneg : ∀ t ∈ Set.Icc 0 y, 0 ≤ h t := by
    intro t ht
    have h0 : h 0 ≤ h t := hh_mono ⟨le_rfl, hy⟩ ht ht.1
    have hh0 : h 0 = 0 := by simp [h]
    linarith
  let g : ℝ → ℝ := fun t => 1 - (Real.exp (t - t ^ 2 / 2) + Real.exp (-t - t ^ 2 / 2)) / 2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-t - t ^ 2 / 2) / 2 * h t) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      exact (hasDerivAt_id' t).sub hp
    have hb : HasDerivAt (fun s : ℝ => -s - s ^ 2 / 2) (-1 - t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      exact (hasDerivAt_id' t).neg.sub hp
    have hg0 := (hasDerivAt_const t (1 : ℝ)).sub ((ha.exp.add hb.exp).div_const 2)
    convert hg0 using 1
    have hsplit : Real.exp (t - t ^ 2 / 2) = Real.exp (-t - t ^ 2 / 2) * Real.exp (2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    dsimp only [h]
    ring
  have hg_mono : MonotoneOn g (Set.Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg_deriv t).deriv]
      exact mul_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (by norm_num))
        (hh_nonneg t (interior_subset ht))
  have hgy : g 0 ≤ g y := hg_mono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hg0 : g 0 = 0 := by simp [g]
  have hle1 : (Real.exp (y - y ^ 2 / 2) + Real.exp (-y - y ^ 2 / 2)) / 2 ≤ 1 := by
    rw [hg0] at hgy
    dsimp only [g] at hgy
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle1 (le_of_lt (Real.exp_pos (y ^ 2 / 2)))
  have hleft :
      (Real.exp (y - y ^ 2 / 2) + Real.exp (-y - y ^ 2 / 2)) / 2 * Real.exp (y ^ 2 / 2) =
      (Real.exp y + Real.exp (-y)) / 2 := by
    have e1 : Real.exp (y - y ^ 2 / 2) * Real.exp (y ^ 2 / 2) = Real.exp y := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-y - y ^ 2 / 2) * Real.exp (y ^ 2 / 2) = Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith [show (Real.exp (y - y ^ 2 / 2) + Real.exp (-y - y ^ 2 / 2)) / 2 * Real.exp (y ^ 2 / 2) =
        (Real.exp (y - y ^ 2 / 2) * Real.exp (y ^ 2 / 2) +
         Real.exp (-y - y ^ 2 / 2) * Real.exp (y ^ 2 / 2)) / 2 by ring]
  linarith

/-- Monotonicity of `t ↦ e^t + e^{-t}` on `[0, ∞)`. -/
lemma exp_add_exp_neg_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a + Real.exp (-a) ≤ Real.exp b + Real.exp (-b) := by
  let q : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt q (Real.exp t - Real.exp (-t)) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    convert h1.add h2 using 1
    ring
  have hmono : MonotoneOn q (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_trans ha (interior_subset ht).1
      have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      linarith
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Sub-Gaussian MGF bound for `U ~ Unif{1, ..., k}` centered at `(k + 1) / 2`. -/
lemma uniform_mgf_bound {k : ℕ} (hk : 1 ≤ k) {l : ℝ} (hl : 0 ≤ l) :
    (∑ i ∈ Finset.range k, Real.exp (l * (((i : ℝ) + 1) - ((k : ℝ) + 1) / 2))) / (k : ℝ) ≤
      Real.exp (l ^ 2 * ((k : ℝ) - 1) ^ 2 / 8) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let z : ℕ → ℝ := fun i => ((i : ℝ) + 1) - ((k : ℝ) + 1) / 2
  have hz_refl : ∀ i ∈ Finset.range k, z (k - 1 - i) = -z i := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    dsimp only [z]
    rw [Nat.cast_sub (by omega : i ≤ k - 1), Nat.cast_sub hk]
    push_cast
    ring
  have hsym : ∑ i ∈ Finset.range k, Real.exp (l * z i) =
      ∑ i ∈ Finset.range k, Real.exp (-(l * z i)) := by
    rw [← Finset.sum_range_reflect (fun i => Real.exp (l * z i)) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hz_refl i hi]
    congr 1
    ring
  have havg : ∑ i ∈ Finset.range k, Real.exp (l * z i) =
      ∑ i ∈ Finset.range k, (Real.exp (l * z i) + Real.exp (-(l * z i))) / 2 := by
    have hsum : ∑ i ∈ Finset.range k, (Real.exp (l * z i) + Real.exp (-(l * z i))) / 2 =
        ((∑ i ∈ Finset.range k, Real.exp (l * z i)) +
         (∑ i ∈ Finset.range k, Real.exp (-(l * z i)))) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hsum, ← hsym]
    ring
  have hbound : ∀ i ∈ Finset.range k,
      (Real.exp (l * z i) + Real.exp (-(l * z i))) / 2 ≤
        Real.exp (l ^ 2 * ((k : ℝ) - 1) ^ 2 / 8) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hi1 : (i : ℝ) ≤ (k : ℝ) - 1 := by
      have : i + 1 ≤ k := hik
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hz_abs : |z i| ≤ ((k : ℝ) - 1) / 2 := by
      rw [abs_le]
      dsimp only [z]
      constructor <;> linarith
    have hab : |l * z i| ≤ l * (((k : ℝ) - 1) / 2) := by
      rw [abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left hz_abs hl
    have hsym_abs : Real.exp (l * z i) + Real.exp (-(l * z i)) =
        Real.exp |l * z i| + Real.exp (-|l * z i|) := by
      rcases le_total 0 (l * z i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_neg, add_comm]
    rw [hsym_abs]
    calc (Real.exp |l * z i| + Real.exp (-|l * z i|)) / 2
        ≤ (Real.exp (l * (((k : ℝ) - 1) / 2)) + Real.exp (-(l * (((k : ℝ) - 1) / 2)))) / 2 :=
          div_le_div_of_nonneg_right (exp_add_exp_neg_mono (abs_nonneg _) hab) (by norm_num)
      _ ≤ Real.exp ((l * (((k : ℝ) - 1) / 2)) ^ 2 / 2) := half_exp_add_exp_neg_le _
      _ = Real.exp (l ^ 2 * ((k : ℝ) - 1) ^ 2 / 8) := by
          congr 1
          ring
  rw [div_le_iff₀ hkpos, havg]
  calc ∑ i ∈ Finset.range k, (Real.exp (l * z i) + Real.exp (-(l * z i))) / 2
      ≤ ∑ _i ∈ Finset.range k, Real.exp (l ^ 2 * ((k : ℝ) - 1) ^ 2 / 8) :=
        Finset.sum_le_sum hbound
    _ = Real.exp (l ^ 2 * ((k : ℝ) - 1) ^ 2 / 8) * (k : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Comparing the sharper sub-Gaussian upper-tail bound against the `A_n + u` form. -/
lemma upper_tail_exp_mono {n A u : ℝ} (hn : 0 < n) (hA : 0 < A) (hu : 0 ≤ u) :
    Real.exp (- u ^ 2 / (2 * n * A)) ≤ Real.exp (- u ^ 2 / (2 * n * (A + u))) := by
  apply Real.exp_le_exp.mpr
  have h1 : 0 < 2 * n * A := by positivity
  have h2 : 2 * n * A ≤ 2 * n * (A + u) := by nlinarith
  have hdiv : u ^ 2 / (2 * n * (A + u)) ≤ u ^ 2 / (2 * n * A) :=
    div_le_div_of_nonneg_left (sq_nonneg u) h1 h2
  simp_rw [neg_div]
  linarith

end MatchingQueryComplexity
