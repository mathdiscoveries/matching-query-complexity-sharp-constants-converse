/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity.ResidualGraph
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Lower Bounds: Martingale Concentration, Expected Cost, and Reconstruction Reduction

Proves the four core lower-bound theorems of `Challenge.lean` for arbitrary
randomized adaptive strategies on arbitrary probability spaces:
1. `clearing_expected_cost_lower_bound`
2. `clearing_lower_tail`
3. `reconstruction_expected_cost_lower_bound`
4. `reconstruction_lower_tail`
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators ENNReal Classical
open MeasureTheory

/-! ## 1. Deterministic Run Invariants -/

lemma detRun_halted_mono {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k s h out}, detRun S M k = .halted s h out →
      ∀ k', k ≤ k' → detRun S M k' = .halted s h out := by
  intro k s h out hrun k' hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hrun
  | succ d ih =>
    rw [← Nat.add_assoc, detRun, ih]

lemma detRun_running_inv {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k h}, detRun S M k = .running h →
      h.length = k ∧ ∃ x y, S h = .query x y := by
  intro k
  induction k with
  | zero =>
    intro h hrun
    simp only [detRun] at hrun
    cases hS : S [] with
    | halt out => simp [hS] at hrun
    | query x y =>
      simp only [hS, RunState.running.injEq] at hrun
      subst hrun
      exact ⟨rfl, x, y, hS⟩
  | succ k ih =>
    intro h' hrun
    simp only [detRun] at hrun
    cases hr : detRun S M k with
    | halted s h out => simp [hr] at hrun
    | running h =>
      simp only [hr] at hrun
      rcases ih hr with ⟨hlen, x, y, hSh⟩
      simp only [hSh] at hrun
      cases hS' : S (h ++ [edgeAnswer M x y]) with
      | halt out => simp [hS'] at hrun
      | query x' y' =>
        simp only [hS', RunState.running.injEq] at hrun
        subst hrun
        exact ⟨by simp [hlen], x', y', hS'⟩

lemma detRun_halted_inv {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k s h out}, detRun S M k = .halted s h out →
      s ≤ k ∧ h.length = s ∧ S h = .halt out ∧ detRun S M s = .halted s h out := by
  intro k
  induction k with
  | zero =>
    intro s h out hrun
    simp only [detRun] at hrun
    cases hS : S [] with
    | query x y => simp [hS] at hrun
    | halt o =>
      simp only [hS, RunState.halted.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ⟨le_rfl, rfl, hS, by simp [detRun, hS]⟩
  | succ k ih =>
    intro s h out hrun
    simp only [detRun] at hrun
    cases hr : detRun S M k with
    | halted s₀ h₀ out₀ =>
      simp only [hr, RunState.halted.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      rcases ih hr with ⟨hle, hlen, hS, hself⟩
      exact ⟨Nat.le_succ_of_le hle, hlen, hS, hself⟩
    | running h₀ =>
      simp only [hr] at hrun
      rcases detRun_running_inv S M hr with ⟨hlen, x, y, hSh⟩
      simp only [hSh] at hrun
      cases hS' : S (h₀ ++ [edgeAnswer M x y]) with
      | query x' y' => simp [hS'] at hrun
      | halt o =>
        simp only [hS', RunState.halted.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        exact ⟨le_rfl, by simp [hlen], hS', by simp [detRun, hr, hSh, hS']⟩

lemma detRun_running_of_lt {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h} (hrun : detRun S M k = .running h) {j : ℕ} (hj : j ≤ k) :
    ∃ h', detRun S M j = .running h' := by
  cases hdj : detRun S M j with
  | running h' => exact ⟨h', rfl⟩
  | halted s h' out =>
    have hcontra := detRun_halted_mono S M hdj k hj
    rw [hrun] at hcontra
    exact nomatch hcontra

lemma detQueryAt_isSome_iff_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    (j : ℕ) : (detQueryAt S M j).isSome = true ↔ ∃ h, detRun S M j = .running h := by
  unfold detQueryAt
  cases hr : detRun S M j with
  | halted s h out => simp
  | running h =>
    rcases detRun_running_inv S M hr with ⟨_, x, y, hSh⟩
    simp [hSh]

lemma detQueryAt_none_of_halted {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k s h out} (hrun : detRun S M k = .halted s h out) {j : ℕ} (hj : s ≤ j) :
    detQueryAt S M j = none := by
  have hself := (detRun_halted_inv S M hrun).2.2.2
  have hmj := detRun_halted_mono S M hself j hj
  simp [detQueryAt, hmj]

lemma detRun_running_of_lt_halted {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k s h out}, detRun S M k = .halted s h out →
      ∀ {j : ℕ}, j < s → ∃ h', detRun S M j = .running h' := by
  intro k
  induction k with
  | zero =>
    intro s h out hrun j hj
    have hle := (detRun_halted_inv S M hrun).1
    omega
  | succ k ih =>
    intro s h out hrun j hj
    simp only [detRun] at hrun
    cases hr : detRun S M k with
    | halted s₀ h₀ out₀ =>
      simp only [hr, RunState.halted.injEq] at hrun
      rcases hrun with ⟨rfl, rfl, rfl⟩
      exact ih hr hj
    | running h₀ =>
      simp only [hr] at hrun
      rcases detRun_running_inv S M hr with ⟨_, x, y, hSh⟩
      simp only [hSh] at hrun
      cases hS' : S (h₀ ++ [edgeAnswer M x y]) with
      | query x' y' => simp [hS'] at hrun
      | halt o =>
        simp only [hS', RunState.halted.injEq] at hrun
        rcases hrun with ⟨rfl, rfl, rfl⟩
        exact detRun_running_of_lt S M hr (Nat.lt_succ_iff.mp hj)

lemma detCost_eq_of_halted {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k s h out} (hrun : detRun S M k = .halted s h out) :
    detCost S M = (s : ENNReal) := by
  unfold detCost
  rw [tsum_eq_sum (s := Finset.range s)]
  · calc ∑ j ∈ Finset.range s, (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0)
        = ∑ _j ∈ Finset.range s, (1 : ENNReal) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hlt : j < s := Finset.mem_range.mp hj
          have hrunj := detRun_running_of_lt_halted S M hrun hlt
          have hsome : (detQueryAt S M j).isSome = true :=
            (detQueryAt_isSome_iff_running S M j).mpr hrunj
          simp [hsome]
      _ = (s : ENNReal) := by simp
  · intro j hj
    have hge : s ≤ j := by
      simp only [Finset.mem_range, not_lt] at hj
      exact hj
    rw [detQueryAt_none_of_halted S M hrun hge]
    simp

lemma detCost_ge_of_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h} (hrun : detRun S M k = .running h) :
    ((k + 1 : ℕ) : ENNReal) ≤ detCost S M := by
  unfold detCost
  calc ((k + 1 : ℕ) : ENNReal)
      = ∑ _j ∈ Finset.range (k + 1), (1 : ENNReal) := by simp
    _ = ∑ j ∈ Finset.range (k + 1),
          (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsome : (detQueryAt S M j).isSome = true :=
          (detQueryAt_isSome_iff_running S M j).mpr (detRun_running_of_lt S M hrun hle)
        simp [hsome]
    _ ≤ ∑' j : ℕ, (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0) :=
        ENNReal.sum_le_tsum _

lemma detRun_halted_of_detCost_le {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {t : ℕ} (hcap : detCost S M ≤ (t : ENNReal)) :
    ∃ s h out, detRun S M t = .halted s h out := by
  cases hr : detRun S M t with
  | halted s h out => exact ⟨s, h, out, rfl⟩
  | running h =>
    have hge := detCost_ge_of_running S M hr
    have hle : ((t + 1 : ℕ) : ENNReal) ≤ (t : ENNReal) := le_trans hge hcap
    have hnat : t + 1 ≤ t := by exact_mod_cast hle
    omega

/-! ## 2. Transcript Replay and Residual-Graph Fiber Equivalence -/

/-- Replay deterministic strategy `S` along a Boolean transcript suffix starting from
prefix `pref`, residual state `st`, and accumulated truncated potential drop `acc`. -/
noncomputable def replayAux {m : Model} {n : ℕ} (S : DetStrategy m n) :
    List Bool → List Bool → ResState m n → ℝ → ResState m n × ℝ
  | _, [], st, acc => (st, acc)
  | pref, b :: bs, st, acc =>
    match S pref with
    | .halt _ => (st, acc)
    | .query x y =>
      replayAux S (pref ++ [b]) bs (st.step x y b) (acc + stepDrop st x y b)

/-- Residual state determined by strategy `S` and answer history `h`. -/
noncomputable def replayState {m : Model} {n : ℕ} (S : DetStrategy m n) (h : List Bool) :
    ResState m n :=
  (replayAux S [] h (ResState.init m n) 0).1

/-- Cumulative truncated potential drop determined by strategy `S` and answer history `h`. -/
noncomputable def replayDrop {m : Model} {n : ℕ} (S : DetStrategy m n) (h : List Bool) : ℝ :=
  (replayAux S [] h (ResState.init m n) 0).2

lemma replayAux_wf {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∀ pref rem st acc, st.WF → (replayAux S pref rem st acc).1.WF := by
  intro pref rem
  induction rem generalizing pref with
  | nil =>
    intro st acc hwf
    exact hwf
  | cons b bs ih =>
    intro st acc hwf
    simp only [replayAux]
    cases S pref with
    | halt _ => exact hwf
    | query x y => exact ih (pref ++ [b]) (st.step x y b) _ (hwf.step x y b)

lemma replayState_wf {m : Model} {n : ℕ} (S : DetStrategy m n) (h : List Bool) :
    (replayState S h).WF :=
  replayAux_wf S [] h (ResState.init m n) 0 (ResState.wf_init m n)

lemma replayAux_telescoping {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∀ pref rem st acc,
      potential st - potential (replayAux S pref rem st acc).1 + acc ≤
        (replayAux S pref rem st acc).2 := by
  intro pref rem
  induction rem generalizing pref with
  | nil =>
    intro st acc
    simp [replayAux]
  | cons b bs ih =>
    intro st acc
    simp only [replayAux]
    cases S pref with
    | halt _ => simp
    | query x y =>
      have hih := ih (pref ++ [b]) (st.step x y b) (acc + stepDrop st x y b)
      have hstep : potential st - potential (st.step x y b) ≤ stepDrop st x y b :=
        le_max_right _ _
      linarith

lemma replayDrop_ge_potential_diff {m : Model} {n : ℕ} (S : DetStrategy m n) (h : List Bool) :
    AVal m n - potential (replayState S h) ≤ replayDrop S h := by
  have h := replayAux_telescoping S [] h (ResState.init m n) 0
  rw [potential_init] at h
  simpa [replayState, replayDrop] using h

lemma replayAux_append_one {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∀ pref h (b : Bool) st acc,
      (∀ p : List Bool, p.length < h.length → ∃ x y, S (pref ++ p) = .query x y) →
      replayAux S pref (h ++ [b]) st acc =
        let res := replayAux S pref h st acc
        match S (pref ++ h) with
        | .halt _ => res
        | .query x y => (res.1.step x y b, res.2 + stepDrop res.1 x y b) := by
  intro pref h
  induction h generalizing pref with
  | nil =>
    intro b st acc _
    simp only [List.nil_append, List.append_nil, replayAux]
  | cons a as ih =>
    intro b st acc hq
    have h0 : ∃ x y, S pref = .query x y := by
      simpa using hq [] (by simp)
    rcases h0 with ⟨x, y, hS⟩
    simp only [List.cons_append, replayAux, hS]
    have hq' : ∀ p : List Bool, p.length < as.length →
        ∃ x' y', S ((pref ++ [a]) ++ p) = .query x' y' := by
      intro p hp
      have := hq (a :: p) (by simp; omega)
      simpa [List.append_assoc] using this
    simpa [List.append_assoc] using ih (pref ++ [a]) b (st.step x y a) (acc + stepDrop st x y a) hq'

lemma detRun_prefix_queries {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k h}, detRun S M k = .running h →
      ∀ p : List Bool, p.length < h.length →
        (∃ suf, h = p ++ suf) → ∃ x y, S p = .query x y := by
  intro k
  induction k with
  | zero =>
    intro h hrun p hp _
    have hlen := (detRun_running_inv S M hrun).1
    omega
  | succ k ih =>
    intro h' hrun p hp hpref
    simp only [detRun] at hrun
    cases hr : detRun S M k with
    | halted _ _ _ => simp [hr] at hrun
    | running h =>
      simp only [hr] at hrun
      rcases detRun_running_inv S M hr with ⟨hlen, x, y, hSh⟩
      simp only [hSh] at hrun
      cases hS' : S (h ++ [edgeAnswer M x y]) with
      | halt _ => simp [hS'] at hrun
      | query x' y' =>
        simp only [hS', RunState.running.injEq] at hrun
        subst hrun
        rcases hpref with ⟨suf, hsuf⟩
        have hlen' : (h ++ [edgeAnswer M x y]).length = k + 1 := by simp [hlen]
        by_cases hpk : p.length = k
        · have hsuf_len : suf.length = 1 := by
            have := congrArg List.length hsuf
            simp [hlen, hpk] at this
            omega
          cases suf with
          | nil => simp at hsuf_len
          | cons b bs =>
            cases bs with
            | cons _ _ => simp at hsuf_len
            | nil =>
              have hpeq : p = h := by
                have := List.append_inj_left hsuf (by omega)
                exact this.symm
              subst hpeq
              exact ⟨x, y, hSh⟩
        · have hplt : p.length < h.length := by omega
          have hpref_h : ∃ suf', h = p ++ suf' := by
            cases hsuf_rev : suf.reverse with
            | nil =>
              have : suf = [] := List.reverse_eq_nil_iff.mp hsuf_rev
              subst this
              simp at hsuf
              have := congrArg List.length hsuf
              omega
            | cons last rest =>
              have hsuf_eq : suf = rest.reverse ++ [last] := by
                simpa using congrArg List.reverse hsuf_rev
              rw [hsuf_eq, ← List.append_assoc] at hsuf
              have hleft := List.append_inj_left hsuf (by
                have := congrArg List.length hsuf
                simp [hlen] at this ⊢
                omega)
              exact ⟨rest.reverse, hleft⟩
          exact ih hr p hplt hpref_h

lemma replayAux_append_of_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h} (hrun : detRun S M k = .running h) (b : Bool) :
    replayAux S [] (h ++ [b]) (ResState.init m n) 0 =
      let res := replayAux S [] h (ResState.init m n) 0
      match S h with
      | .halt _ => res
      | .query x y => (res.1.step x y b, res.2 + stepDrop res.1 x y b) := by
  have hstep : ∀ {j h'}, detRun S M j = .running h' →
      ∀ (b' : Bool),
        replayAux S [] (h' ++ [b']) (ResState.init m n) 0 =
          let res := replayAux S [] h' (ResState.init m n) 0
          match S h' with
          | .halt _ => res
          | .query x y => (res.1.step x y b', res.2 + stepDrop res.1 x y b') := by
    intro j
    induction j with
    | zero =>
      intro h' hrun' b'
      have hlen := (detRun_running_inv S M hrun').1
      cases h' with
      | nil =>
        simp only [List.nil_append, replayAux]
      | cons _ _ => simp at hlen
    | succ j _ =>
      intro h' hrun' b'
      have haux : ∀ p : List Bool, p.length < h'.length →
          (∃ suf, h' = p ++ suf) → ∃ x y, S p = .query x y :=
        detRun_prefix_queries S M hrun'
      -- Direct structural recursion along `h'` using only prefixes of `h'`.
      have hgen : ∀ (pref rem : List Bool) (st : ResState m n) (acc : ℝ),
          pref ++ rem = h' →
          replayAux S pref (rem ++ [b']) st acc =
            let res := replayAux S pref rem st acc
            match S (pref ++ rem) with
            | .halt _ => res
            | .query x y => (res.1.step x y b', res.2 + stepDrop res.1 x y b') := by
        intro pref rem
        induction rem generalizing pref with
        | nil =>
          intro st acc _
          simp only [List.nil_append, List.append_nil, replayAux]
        | cons a as ihas =>
          intro st acc heq
          have hpref_len : pref.length < h'.length := by
            have := congrArg List.length heq
            simp at this
            omega
          rcases haux pref hpref_len ⟨a :: as, heq.symm⟩ with ⟨x, y, hSp⟩
          simp only [List.cons_append, replayAux, hSp]
          have heq' : (pref ++ [a]) ++ as = h' := by simpa [List.append_assoc] using heq
          simpa [List.append_assoc] using
            ihas (pref ++ [a]) (st.step x y a) (acc + stepDrop st x y a) heq'
      simpa using hgen [] h' (ResState.init m n) 0 rfl
  exact hstep hrun b

lemma replayState_append_of_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h x y} (hrun : detRun S M k = .running h) (hSh : S h = .query x y) (b : Bool) :
    replayState S (h ++ [b]) = (replayState S h).step x y b := by
  unfold replayState
  rw [replayAux_append_of_running S M hrun b, hSh]

lemma replayDrop_append_of_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h x y} (hrun : detRun S M k = .running h) (hSh : S h = .query x y) (b : Bool) :
    replayDrop S (h ++ [b]) = replayDrop S h + stepDrop (replayState S h) x y b := by
  unfold replayDrop replayState
  rw [replayAux_append_of_running S M hrun b, hSh]

/-- **Exact residual-graph fiber equivalence:** whenever at least one matching `M₀` is
still running with transcript `h` at step `k`, the set of all matchings running with
transcript `h` at step `k` equals `(replayState S h).feasible`. -/
theorem running_fiber_eq_feasible {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∀ (k : ℕ) (h : List Bool) (M₀ : Matching m n),
      detRun S M₀ k = .running h →
      ∀ M : Matching m n, detRun S M k = .running h ↔ (replayState S h).consistent M := by
  intro k
  induction k with
  | zero =>
    intro h M₀ hrun M
    simp only [detRun] at hrun
    cases hS : S [] with
    | halt _ => simp [hS] at hrun
    | query x y =>
      simp only [hS, RunState.running.injEq] at hrun
      subst hrun
      simp [detRun, hS, replayState, replayAux, ResState.init, ResState.consistent]
  | succ k ih =>
    intro h' M₀ hrun M
    have hrun₀ := hrun
    simp only [detRun] at hrun₀
    cases hr₀ : detRun S M₀ k with
    | halted _ _ _ => simp [hr₀] at hrun₀
    | running h =>
      simp only [hr₀] at hrun₀
      rcases detRun_running_inv S M₀ hr₀ with ⟨hlen, x, y, hSh⟩
      simp only [hSh] at hrun₀
      set b := edgeAnswer M₀ x y
      cases hS' : S (h ++ [b]) with
      | halt _ => simp [hS'] at hrun₀
      | query x' y' =>
        simp only [hS', RunState.running.injEq] at hrun₀
        subst hrun₀
        rw [replayState_append_of_running S M₀ hr₀ hSh b]
        have hwf : (replayState S h).WF := replayState_wf S h
        have hM₀c : (replayState S h).consistent M₀ := (ih h M₀ hr₀ M₀).mp hr₀
        constructor
        · intro hrunM
          simp only [detRun] at hrunM
          cases hrM : detRun S M k with
          | halted _ _ _ => simp [hrM] at hrunM
          | running hM =>
            simp only [hrM] at hrunM
            rcases detRun_running_inv S M hrM with ⟨hlenM, xM, yM, hSM⟩
            simp only [hSM] at hrunM
            cases hSM' : S (hM ++ [edgeAnswer M xM yM]) with
            | halt _ => simp [hSM'] at hrunM
            | query _ _ =>
              simp only [hSM', RunState.running.injEq] at hrunM
              have hlen_eq : hM.length = h.length := by omega
              have heq_h : hM = h := List.append_inj_left hrunM hlen_eq
              have heq_b : edgeAnswer M xM yM = b := by
                have := List.append_inj_right hrunM hlen_eq
                simpa using this
              rw [heq_h] at hrM hSM
              rw [hSh, Action.query.injEq] at hSM
              rw [← hSM.1, ← hSM.2] at heq_b
              have hMc : (replayState S h).consistent M := (ih h M₀ hr₀ M).mp hrM
              exact hwf.consistent_step_iff ⟨hMc, heq_b⟩
        · intro hMc'
          by_cases hf : (replayState S h).isFresh x y = true
          · rcases hwf.consistent_of_step hf hMc' with ⟨hMc, hans⟩
            have hrM : detRun S M k = .running h := (ih h M₀ hr₀ M).mpr hMc
            simp [detRun, hrM, hSh, hans, hS']
          · have hnot : (replayState S h).isFresh x y = false := Bool.eq_false_iff.mpr hf
            have hMc : (replayState S h).consistent M := by
              simpa [ResState.step, hnot] using hMc'
            have hans : edgeAnswer M x y = b := hwf.redundant_answer_const hnot hMc hM₀c
            have hrM : detRun S M k = .running h := (ih h M₀ hr₀ M).mpr hMc
            simp [detRun, hrM, hSh, hans, hS']

/-! ## 3. Step-by-Step Potential Drop and Clearing Lower Bounds -/

/-- Residual state of deterministic strategy `S` on matching `M` after `k` steps. -/
noncomputable def detStateAt {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    (k : ℕ) : ResState m n :=
  match detRun S M k with
  | .running h => replayState S h
  | .halted _ h _ => replayState S h

/-- Cumulative truncated drop of `S` on `M` through step `k`. -/
noncomputable def detDropSum {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    (k : ℕ) : ℝ :=
  match detRun S M k with
  | .running h => replayDrop S h
  | .halted _ h _ => replayDrop S h

/-- Single-step truncated drop of `S` on `M` at step `j` (`0` if already halted). -/
noncomputable def detStepDrop {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    (j : ℕ) : ℝ :=
  match detRun S M j with
  | .halted _ _ _ => 0
  | .running h =>
    match S h with
    | .halt _ => 0
    | .query x y => stepDrop (replayState S h) x y (edgeAnswer M x y)

lemma detStepDrop_nonneg {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) (j : ℕ) :
    0 ≤ detStepDrop S M j := by
  unfold detStepDrop
  cases hr : detRun S M j with
  | halted _ _ _ => exact le_rfl
  | running h =>
    dsimp only
    cases hSh : S h with
    | halt _ => exact le_rfl
    | query x y => exact stepDrop_nonneg _ _ _ _

lemma detDropSum_zero {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    detDropSum S M 0 = 0 := by
  unfold detDropSum
  simp only [detRun]
  cases S [] <;> simp [replayDrop, replayAux]

lemma detDropSum_succ {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) (k : ℕ) :
    detDropSum S M (k + 1) = detDropSum S M k + detStepDrop S M k := by
  unfold detDropSum detStepDrop
  cases hr : detRun S M k with
  | halted s h out =>
    simp [detRun, hr]
  | running h =>
    rcases detRun_running_inv S M hr with ⟨_, x, y, hSh⟩
    simp only [detRun, hr, hSh]
    cases hS' : S (h ++ [edgeAnswer M x y]) <;>
      simp [replayDrop_append_of_running S M hr hSh]

lemma detDropSum_eq_sum {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) (k : ℕ) :
    detDropSum S M k = ∑ j ∈ Finset.range k, detStepDrop S M j := by
  induction k with
  | zero => simp [detDropSum_zero]
  | succ k ih => rw [detDropSum_succ, ih, Finset.sum_range_succ]

lemma detStateAt_consistent {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) (k : ℕ) :
    (detStateAt S M k).consistent M := by
  unfold detStateAt
  cases hr : detRun S M k with
  | running h => exact (running_fiber_eq_feasible S k h M hr M).mp hr
  | halted s h out =>
    dsimp only
    induction k generalizing s h out with
    | zero =>
      simp only [detRun] at hr
      cases hS : S [] with
      | query _ _ => simp [hS] at hr
      | halt _ =>
        simp only [hS, RunState.halted.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        simp [replayState, replayAux, ResState.init, ResState.consistent]
    | succ k ih =>
      simp only [detRun] at hr
      cases hrk : detRun S M k with
      | halted s₀ h₀ out₀ =>
        simp only [hrk, RunState.halted.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        exact ih s₀ h₀ out₀ hrk
      | running h₀ =>
        simp only [hrk] at hr
        rcases detRun_running_inv S M hrk with ⟨_, x, y, hSh⟩
        simp only [hSh] at hr
        cases hS' : S (h₀ ++ [edgeAnswer M x y]) with
        | query _ _ => simp [hS'] at hr
        | halt o =>
          simp only [hS', RunState.halted.injEq] at hr
          rcases hr with ⟨rfl, rfl, rfl⟩
          rw [replayState_append_of_running S M hrk hSh]
          have hwf := replayState_wf S h₀
          have hMc := (running_fiber_eq_feasible S k h₀ M hrk M).mp hrk
          exact hwf.consistent_step_iff ⟨hMc, rfl⟩

lemma detStateAt_active_antitone {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {j k : ℕ} (hjk : j ≤ k) :
    (detStateAt S M k).active ⊆ (detStateAt S M j).active := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    refine Finset.Subset.trans ?_ ih
    rw [← Nat.add_assoc]
    set t := j + d
    unfold detStateAt
    cases hr : detRun S M t with
    | halted s h out =>
      simp [detRun, hr]
    | running h =>
      rcases detRun_running_inv S M hr with ⟨_, x, y, hSh⟩
      simp only [detRun, hr, hSh]
      have hsub : ((replayState S h).step x y (edgeAnswer M x y)).active ⊆ (replayState S h).active := by
        unfold ResState.step
        split_ifs
        · intro v hv
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)
        · exact Finset.Subset.refl _
        · exact Finset.Subset.refl _
      cases S (h ++ [edgeAnswer M x y]) <;>
        simpa [replayState_append_of_running S M hr hSh] using hsub

lemma detStateAt_not_active_after_hit {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {j : ℕ} {q : Fin (2 * n) × Fin (2 * n)} {x : Fin (2 * n)}
    (hq : detQueryAt S M j = some q)
    (hmatch : (q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x)) :
    x ∉ (detStateAt S M (j + 1)).active := by
  unfold detQueryAt at hq
  cases hr : detRun S M j with
  | halted _ _ _ => simp [hr] at hq
  | running h =>
    simp only [hr] at hq
    cases hSh : S h with
    | halt _ => simp [hSh] at hq
    | query u v =>
      simp only [hSh, Option.some.injEq] at hq
      subst hq
      dsimp only at hmatch
      have hstate_j : detStateAt S M j = replayState S h := by simp [detStateAt, hr]
      have hstate_succ : detStateAt S M (j + 1) = (replayState S h).step u v (edgeAnswer M u v) := by
        unfold detStateAt
        simp only [detRun, hr, hSh]
        cases S (h ++ [edgeAnswer M u v]) <;>
          simp [replayState_append_of_running S M hr hSh]
      rw [hstate_succ]
      have hwf := replayState_wf S h
      have hMc : (replayState S h).consistent M := by
        rw [← hstate_j]; exact detStateAt_consistent S M j
      have huv_mate : M.1 u = v := by
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
        · rfl
        · rw [h1, h2, M.invol]
      have hans : edgeAnswer M u v = true := by simp [edgeAnswer, huv_mate]
      rw [hans]
      by_cases hx : x ∈ (replayState S h).active
      · have hmx : M.1 x ∈ (replayState S h).active := hwf.mate_mem_active hMc hx
        have hu : u ∈ (replayState S h).active := by
          rcases hmatch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hv : v ∈ (replayState S h).active := by
          rcases hmatch with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hall : allowedPair m u v = true := huv_mate ▸ M.allowed u
        have hndel : mkEdge u v ∉ (replayState S h).deleted := by
          intro hdel
          exact hMc.2 (mkEdge u v) hdel ((mkEdge_mate_iff M u v).mpr huv_mate)
        have hfresh : (replayState S h).isFresh u v = true := by
          simp [ResState.isFresh, hu, hv, hall, hndel]
        simp only [ResState.step, hfresh, ↓reduceIte]
        rcases hmatch with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · simp
        · simp
      · intro hx'
        have hsub : ((replayState S h).step u v true).active ⊆ (replayState S h).active := by
          unfold ResState.step
          by_cases hf' : (replayState S h).isFresh u v = true
          · simp only [hf', ↓reduceIte]
            intro w hw
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
          · simp only [hf', ↓reduceIte]
            exact Finset.Subset.refl _
        exact hx (hsub hx')

lemma detDropSum_ge_AVal_of_cleared_by {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {K : ℕ}
    (hclr : ∀ x : Fin (2 * n), ∃ j < K, ∃ q : Fin (2 * n) × Fin (2 * n),
      detQueryAt S M j = some q ∧
        ((q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x))) :
    AVal m n ≤ detDropSum S M K := by
  have hact_empty : (detStateAt S M K).active = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases hclr x with ⟨j, hjK, q, hq, hmatch⟩
    have hnot := detStateAt_not_active_after_hit S M hq hmatch
    have hsub := detStateAt_active_antitone S M (Nat.succ_le_of_lt hjK)
    exact hnot (hsub hx)
  have hwf : (detStateAt S M K).WF := by
    unfold detStateAt
    cases detRun S M K <;> exact replayState_wf S _
  have hpot0 : potential (detStateAt S M K) = 0 := potential_empty hwf hact_empty
  unfold detDropSum detStateAt at *
  cases hr : detRun S M K with
  | running h =>
    simp only [hr] at hpot0 ⊢
    linarith [replayDrop_ge_potential_diff S h]
  | halted s h out =>
    simp only [hr] at hpot0 ⊢
    linarith [replayDrop_ge_potential_diff S h]

/-- One-step expected-drift sum bound across all matchings for step `j`. -/
lemma sum_detStepDrop_le {m : Model} {n : ℕ} (S : DetStrategy m n) (j : ℕ) :
    ∑ M : Matching m n, detStepDrop S M j ≤
      ∑ M : Matching m n, if (detQueryAt S M j).isSome then (1 : ℝ) else 0 := by
  classical
  let states := (Finset.univ : Finset (Matching m n)).image (fun M => detRun S M j)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun M => detRun S M j) (t := states)
        (fun M _ => Finset.mem_image_of_mem _ (Finset.mem_univ M)),
      ← Finset.sum_fiberwise_of_maps_to (g := fun M => detRun S M j) (t := states)
        (fun M _ => Finset.mem_image_of_mem _ (Finset.mem_univ M))]
  refine Finset.sum_le_sum fun st hst => ?_
  rcases Finset.mem_image.mp hst with ⟨M₀, _, rfl⟩
  cases hr₀ : detRun S M₀ j with
  | halted s h out =>
    have hzero : ∑ M ∈ Finset.univ.filter (fun M => detRun S M j = .halted s h out),
        detStepDrop S M j = 0 := by
      refine Finset.sum_eq_zero fun M hM => ?_
      have hMr : detRun S M j = .halted s h out := (Finset.mem_filter.mp hM).2
      simp [detStepDrop, hMr]
    rw [hzero]
    refine Finset.sum_nonneg fun M _ => ?_
    split_ifs <;> norm_num
  | running h =>
    have hfib : Finset.univ.filter (fun M => detRun S M j = .running h) =
        (replayState S h).feasible := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ResState.feasible]
      exact running_fiber_eq_feasible S j h M₀ hr₀ M
    rcases detRun_running_inv S M₀ hr₀ with ⟨_, x, y, hSh⟩
    have hlhs : ∑ M ∈ Finset.univ.filter (fun M => detRun S M j = .running h),
        detStepDrop S M j =
        ∑ M ∈ (replayState S h).feasible,
          stepDrop (replayState S h) x y (edgeAnswer M x y) := by
      rw [hfib]
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMr : detRun S M j = .running h :=
        (running_fiber_eq_feasible S j h M₀ hr₀ M).mpr (Finset.mem_filter.mp hM).2
      simp [detStepDrop, hMr, hSh]
    have hrhs : ∑ M ∈ Finset.univ.filter (fun M => detRun S M j = .running h),
        (if (detQueryAt S M j).isSome then (1 : ℝ) else 0) =
        ((replayState S h).feasible.card : ℝ) := by
      rw [hfib]
      calc ∑ M ∈ (replayState S h).feasible,
              (if (detQueryAt S M j).isSome then (1 : ℝ) else 0)
          = ∑ _M ∈ (replayState S h).feasible, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun M hM => ?_
            have hMr : detRun S M j = .running h :=
              (running_fiber_eq_feasible S j h M₀ hr₀ M).mpr (Finset.mem_filter.mp hM).2
            have hsome : (detQueryAt S M j).isSome = true :=
              (detQueryAt_isSome_iff_running S M j).mpr ⟨h, hMr⟩
            simp [hsome]
        _ = ((replayState S h).feasible.card : ℝ) := by simp
    rw [hlhs, hrhs]
    exact sum_stepDrop_le_card (replayState S h) (replayState_wf S h) x y

private lemma ennreal_sum_tsum {α : Type*} (s : Finset α) (f : α → ℕ → ENNReal) :
    ∑ a ∈ s, ∑' j : ℕ, f a j = ∑' j : ℕ, ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, ENNReal.tsum_add]

/-- **Deterministic clearing expected-cost lower bound** (in `ℝ≥0∞`, valid for arbitrary
unbounded-depth strategies). -/
theorem det_clearing_expected_cost_le {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∑ M : Matching m n, (if detCleared S M then ENNReal.ofReal (AVal m n) else 0) ≤
      ∑ M : Matching m n, detCost S M := by
  have hpoint : ∀ M : Matching m n,
      (if detCleared S M then ENNReal.ofReal (AVal m n) else 0) ≤
        ∑' j : ℕ, ENNReal.ofReal (detStepDrop S M j) := by
    intro M
    by_cases hclr : detCleared S M
    · simp only [hclr, ↓reduceIte]
      let j_fn : Fin (2 * n) → ℕ := fun x => Classical.choose (hclr x)
      have hj_spec : ∀ x : Fin (2 * n), ∃ q : Fin (2 * n) × Fin (2 * n),
          detQueryAt S M (j_fn x) = some q ∧
            ((q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x)) :=
        fun x => Classical.choose_spec (hclr x)
      let K : ℕ := (Finset.univ.sup j_fn) + 1
      have hclrK : ∀ x : Fin (2 * n), ∃ j < K, ∃ q : Fin (2 * n) × Fin (2 * n),
          detQueryAt S M j = some q ∧
            ((q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x)) := by
        intro x
        refine ⟨j_fn x, ?_, hj_spec x⟩
        have hle : j_fn x ≤ Finset.univ.sup j_fn := Finset.le_sup (Finset.mem_univ x)
        omega
      have hA : AVal m n ≤ detDropSum S M K := detDropSum_ge_AVal_of_cleared_by S M hclrK
      calc ENNReal.ofReal (AVal m n)
          ≤ ENNReal.ofReal (detDropSum S M K) := ENNReal.ofReal_le_ofReal hA
        _ = ENNReal.ofReal (∑ j ∈ Finset.range K, detStepDrop S M j) := by
            rw [detDropSum_eq_sum]
        _ = ∑ j ∈ Finset.range K, ENNReal.ofReal (detStepDrop S M j) :=
            ENNReal.ofReal_sum_of_nonneg (fun j _ => detStepDrop_nonneg S M j)
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (detStepDrop S M j) := ENNReal.sum_le_tsum _
    · simp [hclr]
  have hstep : ∀ j : ℕ,
      ∑ M : Matching m n, ENNReal.ofReal (detStepDrop S M j) ≤
        ∑ M : Matching m n, (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0) := by
    intro j
    rw [← ENNReal.ofReal_sum_of_nonneg (fun M _ => detStepDrop_nonneg S M j)]
    have hq_eq : ∑ M : Matching m n, (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0) =
        ENNReal.ofReal (∑ M : Matching m n,
          if (detQueryAt S M j).isSome then (1 : ℝ) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun M _ => by split_ifs <;> norm_num)]
      refine Finset.sum_congr rfl fun M _ => ?_
      split_ifs <;> simp
    rw [hq_eq]
    exact ENNReal.ofReal_le_ofReal (sum_detStepDrop_le S j)
  calc ∑ M : Matching m n, (if detCleared S M then ENNReal.ofReal (AVal m n) else 0)
      ≤ ∑ M : Matching m n, ∑' j : ℕ, ENNReal.ofReal (detStepDrop S M j) :=
        Finset.sum_le_sum fun M _ => hpoint M
    _ = ∑' j : ℕ, ∑ M : Matching m n, ENNReal.ofReal (detStepDrop S M j) :=
        ennreal_sum_tsum Finset.univ _
    _ ≤ ∑' j : ℕ, ∑ M : Matching m n,
          (if (detQueryAt S M j).isSome then (1 : ENNReal) else 0) :=
        ENNReal.tsum_le_tsum hstep
    _ = ∑ M : Matching m n, detCost S M := by
        unfold detCost
        exact (ennreal_sum_tsum Finset.univ _).symm

/-- **Deterministic MGF supermartingale induction:** for `n ≥ 1`, `l ≥ 0`, and every `k : ℕ`,
`∑_M exp(l * detDropSum S M k / n) ≤ |Matching| * exp(k * (e^l - 1) / n)`. -/
theorem det_mgf_le {m : Model} {n : ℕ} (hn : 1 ≤ n) (S : DetStrategy m n)
    {l : ℝ} (hl : 0 ≤ l) :
    ∀ k : ℕ,
      ∑ M : Matching m n, Real.exp (l * detDropSum S M k / (n : ℝ)) ≤
        (Fintype.card (Matching m n) : ℝ) *
          Real.exp ((k : ℝ) * (Real.exp l - 1) / (n : ℝ)) := by
  intro k
  induction k with
  | zero =>
    simp [detDropSum_zero]
  | succ k ih =>
    classical
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac_ge : 1 ≤ Real.exp ((Real.exp l - 1) / (n : ℝ)) := by
      apply Real.one_le_exp
      exact div_nonneg (by linarith [Real.one_le_exp hl]) (le_of_lt hnpos)
    let states := (Finset.univ : Finset (Matching m n)).image (fun M => detRun S M k)
    have hstep :
        ∑ M : Matching m n, Real.exp (l * detDropSum S M (k + 1) / (n : ℝ)) ≤
          (∑ M : Matching m n, Real.exp (l * detDropSum S M k / (n : ℝ))) *
            Real.exp ((Real.exp l - 1) / (n : ℝ)) := by
      rw [Finset.sum_mul,
        ← Finset.sum_fiberwise_of_maps_to (g := fun M => detRun S M k) (t := states)
          (fun M _ => Finset.mem_image_of_mem _ (Finset.mem_univ M)),
        ← Finset.sum_fiberwise_of_maps_to (g := fun M => detRun S M k) (t := states)
          (fun M _ => Finset.mem_image_of_mem _ (Finset.mem_univ M))]
      refine Finset.sum_le_sum fun st hst => ?_
      rcases Finset.mem_image.mp hst with ⟨M₀, _, rfl⟩
      cases hr₀ : detRun S M₀ k with
      | halted s h out =>
        refine Finset.sum_le_sum fun M hM => ?_
        have hMr : detRun S M k = .halted s h out := (Finset.mem_filter.mp hM).2
        have hzero : detStepDrop S M k = 0 := by simp [detStepDrop, hMr]
        rw [detDropSum_succ, hzero, add_zero]
        exact le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) hfac_ge
      | running h =>
        have hfib : Finset.univ.filter (fun M => detRun S M k = .running h) =
            (replayState S h).feasible := by
          ext M
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ResState.feasible]
          exact running_fiber_eq_feasible S k h M₀ hr₀ M
        rcases detRun_running_inv S M₀ hr₀ with ⟨_, x, y, hSh⟩
        rw [hfib]
        have hlhs :
            ∑ M ∈ (replayState S h).feasible,
              Real.exp (l * detDropSum S M (k + 1) / (n : ℝ)) =
            Real.exp (l * replayDrop S h / (n : ℝ)) *
              ∑ M ∈ (replayState S h).feasible,
                Real.exp (l * stepDrop (replayState S h) x y (edgeAnswer M x y) / (n : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM => ?_
          have hMr : detRun S M k = .running h :=
            (running_fiber_eq_feasible S k h M₀ hr₀ M).mpr (Finset.mem_filter.mp hM).2
          have hds : detDropSum S M k = replayDrop S h := by simp [detDropSum, hMr]
          have hsd : detStepDrop S M k = stepDrop (replayState S h) x y (edgeAnswer M x y) := by
            simp [detStepDrop, hMr, hSh]
          rw [detDropSum_succ, hds, hsd, ← Real.exp_add]
          congr 1
          ring
        have hrhs :
            ∑ M ∈ (replayState S h).feasible,
              Real.exp (l * detDropSum S M k / (n : ℝ)) *
                Real.exp ((Real.exp l - 1) / (n : ℝ)) =
            Real.exp (l * replayDrop S h / (n : ℝ)) *
              (((replayState S h).feasible.card : ℝ) *
                Real.exp ((Real.exp l - 1) / (n : ℝ))) := by
          calc ∑ M ∈ (replayState S h).feasible,
                Real.exp (l * detDropSum S M k / (n : ℝ)) *
                  Real.exp ((Real.exp l - 1) / (n : ℝ))
              = ∑ _M ∈ (replayState S h).feasible,
                  Real.exp (l * replayDrop S h / (n : ℝ)) *
                    Real.exp ((Real.exp l - 1) / (n : ℝ)) := by
                refine Finset.sum_congr rfl fun M hM => ?_
                have hMr : detRun S M k = .running h :=
                  (running_fiber_eq_feasible S k h M₀ hr₀ M).mpr (Finset.mem_filter.mp hM).2
                simp [detDropSum, hMr]
            _ = ((replayState S h).feasible.card : ℝ) *
                  (Real.exp (l * replayDrop S h / (n : ℝ)) *
                    Real.exp ((Real.exp l - 1) / (n : ℝ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ = Real.exp (l * replayDrop S h / (n : ℝ)) *
                  (((replayState S h).feasible.card : ℝ) *
                    Real.exp ((Real.exp l - 1) / (n : ℝ))) := by ring
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_left
          (sum_exp_stepDrop_le hn (replayState S h) (replayState_wf S h) hl x y)
          (le_of_lt (Real.exp_pos _))
    calc ∑ M : Matching m n, Real.exp (l * detDropSum S M (k + 1) / (n : ℝ))
        ≤ (∑ M : Matching m n, Real.exp (l * detDropSum S M k / (n : ℝ))) *
            Real.exp ((Real.exp l - 1) / (n : ℝ)) := hstep
      _ ≤ ((Fintype.card (Matching m n) : ℝ) *
            Real.exp ((k : ℝ) * (Real.exp l - 1) / (n : ℝ))) *
            Real.exp ((Real.exp l - 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (le_of_lt (Real.exp_pos _))
      _ = (Fintype.card (Matching m n) : ℝ) *
            Real.exp (((k + 1 : ℕ) : ℝ) * (Real.exp l - 1) / (n : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- **Deterministic clearing lower tail** for any strategy making at most `t` queries
with `t < A_n`. -/
theorem det_clearing_lower_tail {m : Model} {n t : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy m n) (hcap : ∀ M, detCost S M ≤ (t : ENNReal))
    (ht : (t : ℝ) < AVal m n) :
    (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) ≤
      (Fintype.card (Matching m n) : ℝ) *
        Real.exp (- (AVal m n - (t : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hnone : ∀ M : Matching m n, ¬ detCleared S M := by
      intro M hclr
      rcases hclr ⟨0, by omega⟩ with ⟨j, q, hq, _⟩
      rcases detRun_halted_of_detCost_le S M (hcap M) with ⟨s, h, out, hrun⟩
      have hs0 : s ≤ 0 := (detRun_halted_inv S M hrun).1
      have hqnone := detQueryAt_none_of_halted S M hrun (by omega : s ≤ j)
      rw [hqnone] at hq
      exact nomatch hq
    have hsum0 : (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun M _ => ?_
      simp [hnone M]
    rw [hsum0]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
  · have htpos : (0 : ℝ) < (t : ℝ) := by
      have : 0 < t := Nat.pos_of_ne_zero ht0
      exact_mod_cast this
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hApos : 0 < AVal m n := AVal_pos m hn
    let l : ℝ := Real.log (AVal m n / (t : ℝ))
    have hl : 0 ≤ l := Real.log_nonneg ((one_le_div htpos).mpr (le_of_lt ht))
    have hmarkov :
        (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) *
          Real.exp (l * AVal m n / (n : ℝ)) ≤
          ∑ M : Matching m n, Real.exp (l * detDropSum S M t / (n : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun M _ => ?_
      by_cases hclr : detCleared S M
      · simp only [hclr, ↓reduceIte, one_mul]
        have hclr_t : ∀ x : Fin (2 * n), ∃ j < t, ∃ q : Fin (2 * n) × Fin (2 * n),
            detQueryAt S M j = some q ∧
              ((q.1 = x ∧ q.2 = M.1 x) ∨ (q.1 = M.1 x ∧ q.2 = x)) := by
          intro x
          rcases hclr x with ⟨j, q, hq, hmatch⟩
          rcases detRun_halted_of_detCost_le S M (hcap M) with ⟨s, h, out, hrun⟩
          have hs_le : s ≤ t := (detRun_halted_inv S M hrun).1
          have hj_lt : j < t := by
            by_contra hge
            have hge' : t ≤ j := not_lt.mp hge
            have hqnone := detQueryAt_none_of_halted S M hrun (le_trans hs_le hge')
            rw [hqnone] at hq
            exact nomatch hq
          exact ⟨j, hj_lt, q, hq, hmatch⟩
        have hdrop : AVal m n ≤ detDropSum S M t := detDropSum_ge_AVal_of_cleared_by S M hclr_t
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdrop hl) (le_of_lt hnpos)
      · simp only [hclr, ↓reduceIte, zero_mul]
        exact le_of_lt (Real.exp_pos _)
    have hmgf := det_mgf_le hn S hl t
    have hcomb :
        (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) *
          Real.exp (l * AVal m n / (n : ℝ)) ≤
          (Fintype.card (Matching m n) : ℝ) *
            Real.exp ((t : ℝ) * (Real.exp l - 1) / (n : ℝ)) :=
      le_trans hmarkov hmgf
    have hdiv :
        (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) ≤
          (Fintype.card (Matching m n) : ℝ) *
            Real.exp ((t : ℝ) / (n : ℝ) * (Real.exp l - 1) - (l / (n : ℝ)) * AVal m n) := by
      have hexp_pos : 0 < Real.exp (l * AVal m n / (n : ℝ)) := Real.exp_pos _
      refine le_of_mul_le_mul_right ?_ hexp_pos
      calc (∑ M : Matching m n, if detCleared S M then (1 : ℝ) else 0) *
              Real.exp (l * AVal m n / (n : ℝ))
          ≤ (Fintype.card (Matching m n) : ℝ) *
              Real.exp ((t : ℝ) * (Real.exp l - 1) / (n : ℝ)) := hcomb
        _ = (Fintype.card (Matching m n) : ℝ) *
              Real.exp ((t : ℝ) / (n : ℝ) * (Real.exp l - 1) - (l / (n : ℝ)) * AVal m n) *
              Real.exp (l * AVal m n / (n : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    exact le_trans hdiv
      (mul_le_mul_of_nonneg_left (lower_tail_exponent_bound hnpos htpos ht) (Nat.cast_nonneg _))

/-! ## 4. Reconstruction-to-Clearing Reduction (`appendVerify`) -/

/-- Canonical sorted list of the `n` unordered matched pairs `{x, M(x)}` (`x < M(x)`). -/
def matchingPairs {m : Model} {n : ℕ} (M : Matching m n) :
    List (Fin (2 * n) × Fin (2 * n)) :=
  ((Finset.univ.filter (fun x : Fin (2 * n) => x < M.1 x)).sort (· ≤ ·)).map (fun x => (x, M.1 x))

lemma matchingPairs_length {m : Model} {n : ℕ} (M : Matching m n) :
    (matchingPairs M).length = n := by
  unfold matchingPairs
  rw [List.length_map, Finset.length_sort]
  let A := Finset.univ.filter (fun x : Fin (2 * n) => x < M.1 x)
  let B := Finset.univ.filter (fun x : Fin (2 * n) => ¬ x < M.1 x)
  have hsum : A.card + B.card = 2 * n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (p := fun x => x < M.1 x)
    simpa [A, B, Fintype.card_fin] using this
  have heq : A.card = B.card := by
    refine Finset.card_bij (fun x _ => M.1 x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [M.invol]
      exact not_lt.mpr (le_of_lt hx.2)
    · intro x₁ _ x₂ _ h
      exact M.injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨M.1 y, ?_, M.invol y⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [M.invol]
      have hne : M.1 y ≠ y := (M.ne_mate y).symm
      exact lt_of_le_of_ne (not_lt.mp hy.2) hne
  change A.card = n
  omega

lemma matchingPairs_mem_mate {m : Model} {n : ℕ} (M : Matching m n)
    {q : Fin (2 * n) × Fin (2 * n)} (hq : q ∈ matchingPairs M) : M.1 q.1 = q.2 := by
  unfold matchingPairs at hq
  rcases List.mem_map.mp hq with ⟨x, _, rfl⟩
  rfl

lemma matchingPairs_covers {m : Model} {n : ℕ} (M : Matching m n) (x : Fin (2 * n)) :
    (x, M.1 x) ∈ matchingPairs M ∨ (M.1 x, x) ∈ matchingPairs M := by
  unfold matchingPairs
  rcases lt_or_gt_of_ne (M.ne_mate x) with hlt | hgt
  · left
    refine List.mem_map.mpr ⟨x, ?_, rfl⟩
    rw [Finset.mem_sort, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hlt⟩
  · right
    refine List.mem_map.mpr ⟨M.1 x, ?_, by simp [M.invol]⟩
    rw [Finset.mem_sort, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [M.invol]; exact hgt⟩

/-- Locate the first prefix along `pref ++ rem` where `S` halts, returning its output
and the remaining suffix. -/
def findHalt {m : Model} {n : ℕ} (S : DetStrategy m n) :
    List Bool → List Bool → Option (Option (Matching m n) × List Bool)
  | pref, [] =>
    match S pref with
    | .halt out => some (out, [])
    | .query _ _ => none
  | pref, b :: bs =>
    match S pref with
    | .halt out => some (out, b :: bs)
    | .query _ _ => findHalt S (pref ++ [b]) bs

/-- Append up to `n` verification queries of the proposed matching after `S` halts,
stopping immediately on failure or invalid (`none`) output. -/
def appendVerify {m : Model} {n : ℕ} (S : DetStrategy m n) (h : List Bool) : Action m n :=
  match findHalt S [] h with
  | none => S h
  | some (none, _) => .halt none
  | some (some Mhat, suf) =>
    if false ∈ suf then
      .halt none
    else
      match (matchingPairs Mhat)[suf.length]? with
      | some (x, y) => .query x y
      | none => .halt (some Mhat)

lemma findHalt_eq_none_of_running {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k h} (hrun : detRun S M k = .running h) :
    findHalt S [] h = none := by
  have hgen : ∀ (pref rem : List Bool), pref ++ rem = h → findHalt S pref rem = none := by
    intro pref rem
    induction rem generalizing pref with
    | nil =>
      intro heq
      rw [List.append_nil] at heq
      subst heq
      rcases detRun_running_inv S M hrun with ⟨_, x, y, hSh⟩
      simp [findHalt, hSh]
    | cons a as ih =>
      intro heq
      have hlt : pref.length < h.length := by
        have := congrArg List.length heq
        simp at this
        omega
      rcases detRun_prefix_queries S M hrun pref hlt ⟨a :: as, heq.symm⟩ with ⟨x, y, hSp⟩
      simp only [findHalt, hSp]
      exact ih (pref ++ [a]) (by simpa [List.append_assoc] using heq)
  exact hgen [] h rfl

lemma findHalt_append_of_halted {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k s h out} (hrun : detRun S M k = .halted s h out) (suf : List Bool) :
    findHalt S [] (h ++ suf) = some (out, suf) := by
  rcases detRun_halted_inv S M hrun with ⟨_, hlen, hSh, hself⟩
  have hpref_q : ∀ p : List Bool, p.length < h.length →
      (∃ r, h = p ++ r) → ∃ x y, S p = .query x y := by
    intro p hp ⟨r, hr⟩
    have hlt_s : p.length < s := by omega
    rcases detRun_running_of_lt_halted S M hrun hlt_s with ⟨hp', hrunp⟩
    -- Notice `hp'` is the prefix of `h` of length `p.length`!
    -- Show by induction from `hself`: for every `j < s`, `detRun S M j = .running (h.take j)`.
    have htake : ∀ j ≤ s, ∀ h', detRun S M j = .running h' → h' = h.take j := by
      have htake_aux : ∀ (d j : ℕ), j + d = s → ∀ h', detRun S M j = .running h' → h' = h.take j := by
        intro d
        induction d with
        | zero =>
          intro j hj h' hrun'
          have hjs : j = s := by omega
          subst hjs
          rw [hself] at hrun'
          exact nomatch hrun'
        | succ d ihd =>
          intro j hj h' hrun'
          have hlt1 : j + 1 ≤ s := by omega
          have hinv := detRun_running_inv S M hrun'
          rcases hinv with ⟨hlenm, x, y, hSm⟩
          have hnext : detRun S M (j + 1) =
              match S (h' ++ [edgeAnswer M x y]) with
              | .halt o => .halted (j + 1) (h' ++ [edgeAnswer M x y]) o
              | .query _ _ => .running (h' ++ [edgeAnswer M x y]) := by
            simp only [detRun, hrun', hSm]
            cases S (h' ++ [edgeAnswer M x y]) <;> rfl
          cases hSn : S (h' ++ [edgeAnswer M x y]) with
          | halt o =>
            simp only [hSn] at hnext
            have hmono := detRun_halted_mono S M hnext s hlt1
            rw [hself] at hmono
            simp only [RunState.halted.injEq] at hmono
            rcases hmono with ⟨rfl, rfl, _⟩
            have : (h' ++ [edgeAnswer M x y]).take h'.length = h' := by simp
            rw [← hlenm]
            exact this.symm
          | query _ _ =>
            simp only [hSn] at hnext
            have hih := ihd (j + 1) (by omega) (h' ++ [edgeAnswer M x y]) hnext
            have htake_eq : (h' ++ [edgeAnswer M x y]).take j = (h.take (j + 1)).take j :=
              congrArg (List.take j) hih
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ j)] at htake_eq
            have hl : (h' ++ [edgeAnswer M x y]).take j = h' := by
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            rw [hl] at htake_eq
            exact htake_eq
      intro j hj h' hrun'
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      exact htake_aux d j hd.symm h' hrun'
    have hpeq : hp' = h.take p.length := htake p.length (le_of_lt hlt_s) hp' hrunp
    have hptake : h.take p.length = p := by
      rw [hr, List.take_left]
    rw [hptake] at hpeq
    subst hpeq
    exact (detRun_running_inv S M hrunp).2
  have hgen : ∀ (pref rem : List Bool), pref ++ rem = h →
      findHalt S pref (rem ++ suf) = some (out, suf) := by
    intro pref rem
    induction rem generalizing pref with
    | nil =>
      intro heq
      rw [List.append_nil] at heq
      subst heq
      cases suf with
      | nil => simp [findHalt, hSh]
      | cons b bs => simp [findHalt, hSh]
    | cons a as ih =>
      intro heq
      have hlt : pref.length < h.length := by
        have := congrArg List.length heq
        simp at this
        omega
      rcases hpref_q pref hlt ⟨a :: as, heq.symm⟩ with ⟨x, y, hSp⟩
      simp only [List.cons_append, findHalt, hSp]
      exact ih (pref ++ [a]) (by simpa [List.append_assoc] using heq)
  exact hgen [] h rfl

lemma detRun_appendVerify_prefix {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    ∀ {k h}, detRun S M k = .running h → detRun (appendVerify S) M k = .running h := by
  intro k
  induction k with
  | zero =>
    intro h hrun
    have hfh := findHalt_eq_none_of_running S M hrun
    simp only [detRun] at hrun ⊢
    cases hS : S [] with
    | halt _ => simp [hS] at hrun
    | query x y =>
      simp only [hS, RunState.running.injEq] at hrun
      subst hrun
      simp [appendVerify, hfh, hS]
  | succ k ih =>
    intro h' hrun
    have hfh' := findHalt_eq_none_of_running S M hrun
    simp only [detRun] at hrun
    cases hr : detRun S M k with
    | halted _ _ _ => simp [hr] at hrun
    | running h =>
      simp only [hr] at hrun
      rcases detRun_running_inv S M hr with ⟨_, x, y, hSh⟩
      simp only [hSh] at hrun
      cases hS' : S (h ++ [edgeAnswer M x y]) with
      | halt _ => simp [hS'] at hrun
      | query x' y' =>
        simp only [hS', RunState.running.injEq] at hrun
        subst hrun
        have hfh := findHalt_eq_none_of_running S M hr
        have hprev := ih hr
        simp [detRun, hprev, appendVerify, hfh, hfh', hSh, hS']

lemma appendVerify_after_halt {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n)
    {k s h out} (hrun : detRun S M k = .halted s h out) :
    detCost (appendVerify S) M ≤ detCost S M + (n : ENNReal) ∧
    (out = some M → detCleared (appendVerify S) M) := by
  rcases detRun_halted_inv S M hrun with ⟨_, hlen, hSh, hself⟩
  have hcostS : detCost S M = (s : ENNReal) := detCost_eq_of_halted S M hrun
  -- First establish the state of `appendVerify S` at step `s`:
  have hbase : detRun (appendVerify S) M s =
      match appendVerify S h with
      | .halt o => .halted s h o
      | .query _ _ => .running h := by
    cases s with
    | zero =>
      cases h with
      | nil =>
        simp only [detRun]
        cases appendVerify S [] <;> rfl
      | cons _ _ => simp at hlen
    | succ s' =>
      rcases detRun_running_of_lt_halted S M hself (Nat.lt_succ_self s') with ⟨h₀, hr₀⟩
      have hprev := detRun_appendVerify_prefix S M hr₀
      have hfh₀ := findHalt_eq_none_of_running S M hr₀
      rcases detRun_running_inv S M hr₀ with ⟨_, x, y, hSh₀⟩
      have heq_h : h = h₀ ++ [edgeAnswer M x y] := by
        simp only [detRun, hr₀, hSh₀] at hself
        cases hS' : S (h₀ ++ [edgeAnswer M x y]) with
        | query _ _ => simp [hS'] at hself
        | halt o =>
          simp only [hS', RunState.halted.injEq] at hself
          exact hself.2.1.symm
      have hap₀ : appendVerify S h₀ = .query x y := by simp [appendVerify, hfh₀, hSh₀]
      simp only [detRun, hprev, hap₀, ← heq_h]
      cases appendVerify S h <;> rfl
  cases out with
  | none =>
    have hap : appendVerify S h = .halt none := by
      have hfh := findHalt_append_of_halted S M hself []
      rw [List.append_nil] at hfh
      simp [appendVerify, hfh]
    rw [hap] at hbase
    have hcostA : detCost (appendVerify S) M = (s : ENNReal) :=
      detCost_eq_of_halted (appendVerify S) M hbase
    refine ⟨by rw [hcostA, hcostS]; exact le_self_add, fun h => nomatch h⟩
  | some Mhat =>
    -- Trace up to `n = (matchingPairs Mhat).length` verification steps starting from `s`.
    have hlen_mp : (matchingPairs Mhat).length = n := matchingPairs_length Mhat
    have hstep_ver : ∀ i ≤ n,
        (∃ s' h' o', detRun (appendVerify S) M (s + i) = .halted s' h' o') ∨
        (detRun (appendVerify S) M (s + i) = .running (h ++ List.replicate i true) ∧
          (∀ j < i, ∀ (hj : j < (matchingPairs Mhat).length),
            detQueryAt (appendVerify S) M (s + j) = some ((matchingPairs Mhat)[j]'hj))) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [Nat.add_zero, List.replicate_zero, List.append_nil]
        cases hA : appendVerify S h with
        | halt o =>
          rw [hA] at hbase
          exact Or.inl ⟨s, h, o, hbase⟩
        | query x y =>
          rw [hA] at hbase
          exact Or.inr ⟨hbase, fun j hj => by omega⟩
      | succ i ih =>
        intro hi
        rcases ih (Nat.le_of_succ_le hi) with ⟨s', h', o', hhalted⟩ | ⟨hrun_i, hq_i⟩
        · exact Or.inl ⟨s', h', o',
            detRun_halted_mono (appendVerify S) M hhalted (s + (i + 1)) (by omega)⟩
        · have hi_lt : i < (matchingPairs Mhat).length := by omega
          have hfh_i : findHalt S [] (h ++ List.replicate i true) =
              some (some Mhat, List.replicate i true) :=
            findHalt_append_of_halted S M hself (List.replicate i true)
          have hnf_i : false ∉ List.replicate i true := by simp
          have hget : (matchingPairs Mhat)[i]? = some ((matchingPairs Mhat)[i]'hi_lt) :=
            List.getElem?_eq_getElem hi_lt
          set p := (matchingPairs Mhat)[i]'hi_lt
          have hap_i : appendVerify S (h ++ List.replicate i true) = .query p.1 p.2 := by
            simp [appendVerify, hfh_i, hnf_i, hget]
          have hnext : detRun (appendVerify S) M (s + i + 1) =
              let h' := (h ++ List.replicate i true) ++ [edgeAnswer M p.1 p.2]
              match appendVerify S h' with
              | .halt o => .halted (s + i + 1) h' o
              | .query _ _ => .running h' := by
            dsimp only
            simp only [detRun, hrun_i, hap_i]
            cases appendVerify S ((h ++ List.replicate i true) ++ [edgeAnswer M p.1 p.2]) <;> rfl
          cases hans : edgeAnswer M p.1 p.2 with
          | false =>
            have hfh_f : findHalt S [] ((h ++ List.replicate i true) ++ [false]) =
                some (some Mhat, List.replicate i true ++ [false]) := by
              rw [List.append_assoc]
              exact findHalt_append_of_halted S M hself _
            have hf_mem : false ∈ List.replicate i true ++ [false] := by simp
            have hap_f : appendVerify S ((h ++ List.replicate i true) ++ [false]) = .halt none := by
              simp only [appendVerify, hfh_f, hf_mem, ↓reduceIte]
            dsimp only at hnext
            rw [hans, hap_f] at hnext
            exact Or.inl ⟨s + i + 1, _, none, by simpa [Nat.add_assoc] using hnext⟩
          | true =>
            have hrep : (h ++ List.replicate i true) ++ [true] = h ++ List.replicate (i + 1) true := by
              rw [List.append_assoc, ← List.replicate_succ']
            rw [hans] at hnext
            simp only [hrep] at hnext
            cases hAn : appendVerify S (h ++ List.replicate (i + 1) true) with
            | halt o =>
              rw [hAn] at hnext
              exact Or.inl ⟨s + i + 1, _, o, by simpa [Nat.add_assoc] using hnext⟩
            | query _ _ =>
              rw [hAn] at hnext
              refine Or.inr ⟨by simpa [Nat.add_assoc] using hnext, ?_⟩
              intro j hj hjlen
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hq_i j hlt hjlen
              · simp [detQueryAt, hrun_i, hap_i, p]
    -- At `i = n`, `appendVerify S (h ++ List.replicate n true) = .halt (some Mhat)`, so it MUST halt!
    have hhalt_n : ∃ s' h' o', detRun (appendVerify S) M (s + n) = .halted s' h' o' := by
      rcases hstep_ver n le_rfl with h | ⟨hrun_n, _⟩
      · exact h
      · exfalso
        rcases detRun_running_inv (appendVerify S) M hrun_n with ⟨_, x, y, hSq⟩
        have hfh_n := findHalt_append_of_halted S M hself (List.replicate n true)
        have hnf_n : false ∉ List.replicate n true := by simp
        have hnone : (matchingPairs Mhat)[n]? = none := by
          rw [List.getElem?_eq_none (by omega)]
        have hap_n : appendVerify S (h ++ List.replicate n true) = .halt (some Mhat) := by
          simp [appendVerify, hfh_n, hnf_n, hnone]
        rw [hap_n] at hSq
        exact nomatch hSq
    constructor
    · rcases hhalt_n with ⟨s', h', o', hrun_n⟩
      have hcostA := detCost_eq_of_halted (appendVerify S) M hrun_n
      have hs'_le : s' ≤ s + n := (detRun_halted_inv (appendVerify S) M hrun_n).1
      rw [hcostA, hcostS]
      exact_mod_cast hs'_le
    · intro hEq
      cases hEq
      -- When `Mhat = M`, every verification query answers `true`, so all `n` pairs are queried!
      have htrace_M : ∀ i ≤ n,
          (i < n → detRun (appendVerify S) M (s + i) = .running (h ++ List.replicate i true)) ∧
          (∀ j < i, ∀ (hj : j < (matchingPairs M).length),
            detQueryAt (appendVerify S) M (s + j) = some ((matchingPairs M)[j]'hj)) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨fun h0 => ?_, fun j hj => by omega⟩
          have h0lt : 0 < (matchingPairs M).length := by omega
          have hfh0 := findHalt_append_of_halted S M hself []
          rw [List.append_nil] at hfh0
          have hget0 : (matchingPairs M)[0]? = some ((matchingPairs M)[0]'h0lt) :=
            List.getElem?_eq_getElem h0lt
          have hap0 : appendVerify S h = .query ((matchingPairs M)[0]'h0lt).1
              ((matchingPairs M)[0]'h0lt).2 := by
            simp [appendVerify, hfh0, hget0]
          simpa [hap0] using hbase
        | succ i ih =>
          intro hi
          rcases ih (Nat.le_of_succ_le hi) with ⟨hrun_i_fn, hq_i⟩
          have hrun_i : detRun (appendVerify S) M (s + i) = .running (h ++ List.replicate i true) :=
            hrun_i_fn (by omega)
          have hi_lt : i < (matchingPairs M).length := by omega
          have hfh_i := findHalt_append_of_halted S M hself (List.replicate i true)
          have hnf_i : false ∉ List.replicate i true := by simp
          have hget : (matchingPairs M)[i]? = some ((matchingPairs M)[i]'hi_lt) :=
            List.getElem?_eq_getElem hi_lt
          set p := (matchingPairs M)[i]'hi_lt
          have hap_i : appendVerify S (h ++ List.replicate i true) = .query p.1 p.2 := by
            simp [appendVerify, hfh_i, hnf_i, hget]
          have hp_mem : p ∈ matchingPairs M := List.getElem_mem hi_lt
          have hans : edgeAnswer M p.1 p.2 = true := by
            simp [edgeAnswer, matchingPairs_mem_mate M hp_mem]
          have hrep : (h ++ List.replicate i true) ++ [true] = h ++ List.replicate (i + 1) true := by
            rw [List.append_assoc, ← List.replicate_succ']
          refine ⟨fun hilt => ?_, fun j hj hjlen => ?_⟩
          · have hi1_lt : i + 1 < (matchingPairs M).length := by omega
            have hfh1 := findHalt_append_of_halted S M hself (List.replicate (i + 1) true)
            have hnf1 : false ∉ List.replicate (i + 1) true := by simp
            have hget1 : (matchingPairs M)[i + 1]? = some ((matchingPairs M)[i + 1]'hi1_lt) :=
              List.getElem?_eq_getElem hi1_lt
            have hap1 : appendVerify S (h ++ List.replicate (i + 1) true) =
                .query ((matchingPairs M)[i + 1]'hi1_lt).1 ((matchingPairs M)[i + 1]'hi1_lt).2 := by
              simp [appendVerify, hfh1, hnf1, hget1]
            rw [show s + (i + 1) = (s + i) + 1 by omega]
            simp only [detRun, hrun_i, hap_i, hans, hrep, hap1]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hq_i j hlt hjlen
            · simp [detQueryAt, hrun_i, hap_i, p]
      intro x
      have hq_all := (htrace_M n le_rfl).2
      rcases matchingPairs_covers M x with hmem | hmem
      · rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjval⟩
        refine ⟨s + j, (matchingPairs M)[j]'hj, hq_all j (by omega) hj, Or.inl ?_⟩
        rw [hjval]
        exact ⟨rfl, rfl⟩
      · rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjval⟩
        refine ⟨s + j, (matchingPairs M)[j]'hj, hq_all j (by omega) hj, Or.inr ?_⟩
        rw [hjval]
        exact ⟨rfl, rfl⟩

lemma appendVerify_cost_le {m : Model} {n : ℕ} (S : DetStrategy m n) (M : Matching m n) :
    detCost (appendVerify S) M ≤ detCost S M + (n : ENNReal) := by
  by_cases hhalt : ∃ k s h out, detRun S M k = .halted s h out
  · rcases hhalt with ⟨k, s, h, out, hrun⟩
    exact (appendVerify_after_halt S M hrun).1
  · have htop : detCost S M = ⊤ := by
      have hall : ∀ k : ℕ, (k : ENNReal) ≤ detCost S M := by
        intro k
        cases hr : detRun S M k with
        | halted s h out => exact absurd ⟨k, s, h, out, hr⟩ hhalt
        | running h =>
          exact le_trans (by exact_mod_cast Nat.le_succ k) (detCost_ge_of_running S M hr)
      by_contra hfin
      obtain ⟨k, hk⟩ := exists_nat_gt (detCost S M).toReal
      have hle := hall k
      have : (k : ℝ) ≤ (detCost S M).toReal := by
        have := ENNReal.toReal_mono hfin hle
        simpa using this
      linarith
    rw [htop, top_add]
    exact le_top

lemma detCleared_appendVerify_of_reconstructs {m : Model} {n : ℕ} (S : DetStrategy m n)
    (M : Matching m n) (hrec : detReconstructs S M) :
    detCleared (appendVerify S) M := by
  rcases hrec with ⟨k, s, h, hrun⟩
  exact (appendVerify_after_halt S M hrun).2 rfl

/-- Deterministic expected-cost lower bound for reconstruction. -/
theorem det_reconstruction_expected_cost_le {m : Model} {n : ℕ} (S : DetStrategy m n) :
    ∑ M : Matching m n, (if detReconstructs S M then ENNReal.ofReal (AVal m n) else 0) ≤
      (∑ M : Matching m n, detCost S M) + (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal) := by
  calc ∑ M : Matching m n, (if detReconstructs S M then ENNReal.ofReal (AVal m n) else 0)
      ≤ ∑ M : Matching m n, (if detCleared (appendVerify S) M then ENNReal.ofReal (AVal m n) else 0) := by
        refine Finset.sum_le_sum fun M _ => ?_
        by_cases hr : detReconstructs S M
        · simp [hr, detCleared_appendVerify_of_reconstructs S M hr]
        · simp [hr]
    _ ≤ ∑ M : Matching m n, detCost (appendVerify S) M :=
        det_clearing_expected_cost_le (appendVerify S)
    _ ≤ ∑ M : Matching m n, (detCost S M + (n : ENNReal)) :=
        Finset.sum_le_sum fun M _ => appendVerify_cost_le S M
    _ = (∑ M : Matching m n, detCost S M) +
          (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal) := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Deterministic lower tail for reconstruction at cap `t` with `t + n < A_n`. -/
theorem det_reconstruction_lower_tail {m : Model} {n t : ℕ} (hn : 1 ≤ n)
    (S : DetStrategy m n) (hcap : ∀ M, detCost S M ≤ (t : ENNReal))
    (ht : (t : ℝ) + (n : ℝ) < AVal m n) :
    (∑ M : Matching m n, if detReconstructs S M then (1 : ℝ) else 0) ≤
      (Fintype.card (Matching m n) : ℝ) *
        Real.exp (- (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  have hcap' : ∀ M, detCost (appendVerify S) M ≤ ((t + n : ℕ) : ENNReal) := by
    intro M
    push_cast
    exact le_trans (appendVerify_cost_le S M) (add_le_add (hcap M) le_rfl)
  have ht' : ((t + n : ℕ) : ℝ) < AVal m n := by push_cast; exact ht
  have hclr := det_clearing_lower_tail hn (appendVerify S) hcap' ht'
  have hrew : AVal m n - ((t + n : ℕ) : ℝ) = AVal m n - (t : ℝ) - (n : ℝ) := by
    push_cast; ring
  rw [hrew] at hclr
  refine le_trans ?_ hclr
  refine Finset.sum_le_sum fun M _ => ?_
  by_cases hr : detReconstructs S M
  · simp [hr, detCleared_appendVerify_of_reconstructs S M hr]
  · simp only [hr, ↓reduceIte]
    split_ifs <;> norm_num

/-! ## 5. Measurability and Averaging Over Arbitrary Randomized Strategies -/

lemma measurableSet_detRun_eq {m : Model} {n : ℕ} (R : RandStrategy m n) (M : Matching m n) :
    ∀ (k : ℕ) (st : RunState m n),
      MeasurableSet[R.meas] {ω : R.Coin | detRun (R.strat ω) M k = st} := by
  letI := R.meas
  intro k
  induction k with
  | zero =>
    intro st
    cases st with
    | running h =>
      by_cases hnil : h = []
      · subst hnil
        have heq : {ω : R.Coin | detRun (R.strat ω) M 0 = .running []} =
            ⋃ q : Fin (2 * n) × Fin (2 * n), {ω : R.Coin | R.strat ω [] = .query q.1 q.2} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, detRun]
          cases hS : R.strat ω [] with
          | halt _ => simp
          | query x y =>
            simp only [true_iff]
            exact ⟨(x, y), rfl⟩
        rw [heq]
        exact MeasurableSet.iUnion fun q => R.measurable_action [] (.query q.1 q.2)
      · have hempty : {ω : R.Coin | detRun (R.strat ω) M 0 = .running h} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, detRun]
          cases R.strat ω [] <;> simp [hnil]
        rw [hempty]
        exact MeasurableSet.empty
    | halted s h out =>
      by_cases h0 : s = 0 ∧ h = []
      · rcases h0 with ⟨rfl, rfl⟩
        have heq : {ω : R.Coin | detRun (R.strat ω) M 0 = .halted 0 [] out} =
            {ω : R.Coin | R.strat ω [] = .halt out} := by
          ext ω
          simp only [Set.mem_ofPred_eq, detRun]
          cases R.strat ω [] <;> simp
        rw [heq]
        exact R.measurable_action [] (.halt out)
      · have hempty : {ω : R.Coin | detRun (R.strat ω) M 0 = .halted s h out} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, detRun]
          cases R.strat ω [] with
          | query _ _ => simp
          | halt o =>
            simp only [RunState.halted.injEq]
            rintro ⟨rfl, rfl, _⟩
            exact h0 ⟨rfl, rfl⟩
        rw [hempty]
        exact MeasurableSet.empty
  | succ k ih =>
    intro st
    cases st with
    | running h' =>
      by_cases hlen : h'.length = k + 1
      · let h := h'.dropLast
        let b := h'.getLast (by intro he; subst he; simp at hlen)
        have hh' : h' = h ++ [b] := (List.dropLast_append_getLast _).symm
        have heq : {ω : R.Coin | detRun (R.strat ω) M (k + 1) = .running h'} =
            ({ω : R.Coin | detRun (R.strat ω) M k = .running h} ∩
              ⋃ q : Fin (2 * n) × Fin (2 * n),
                if edgeAnswer M q.1 q.2 = b then {ω | R.strat ω h = .query q.1 q.2} else ∅) ∩
            (⋃ q' : Fin (2 * n) × Fin (2 * n), {ω | R.strat ω h' = .query q'.1 q'.2}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · intro hr1
            simp only [detRun] at hr1
            cases hrk : detRun (R.strat ω) M k with
            | halted _ _ _ => simp [hrk] at hr1
            | running h₀ =>
              simp only [hrk] at hr1
              rcases detRun_running_inv (R.strat ω) M hrk with ⟨hlen₀, x, y, hSh₀⟩
              simp only [hSh₀] at hr1
              cases hS' : R.strat ω (h₀ ++ [edgeAnswer M x y]) with
              | halt _ => simp [hS'] at hr1
              | query x' y' =>
                simp only [hS', RunState.running.injEq] at hr1
                have hlenh : h.length = k := by simp [h, hlen]
                have heqh : h₀ = h := List.append_inj_left (hr1.trans hh') (by omega)
                have heqb : edgeAnswer M x y = b := by
                  have := List.append_inj_right (hr1.trans hh') (by omega)
                  simpa using this
                subst heqh
                refine ⟨⟨rfl, ⟨(x, y), by simp [heqb, hSh₀]⟩⟩, ⟨(x', y'), ?_⟩⟩
                rwa [← hr1]
          · rintro ⟨⟨hrk, ⟨⟨x, y⟩, hq⟩⟩, ⟨⟨x', y'⟩, hq'⟩⟩
            by_cases heb : edgeAnswer M x y = b
            · simp only [heb, ↓reduceIte, Set.mem_ofPred_eq] at hq
              simp only [detRun, hrk, hq, heb, ← hh', hq']
            · simp [heb] at hq
        rw [heq]
        refine ((ih (.running h)).inter (MeasurableSet.iUnion fun q => ?_)).inter
          (MeasurableSet.iUnion fun q' => R.measurable_action h' (.query q'.1 q'.2))
        split_ifs
        · exact R.measurable_action h (.query q.1 q.2)
        · exact MeasurableSet.empty
      · have hempty : {ω : R.Coin | detRun (R.strat ω) M (k + 1) = .running h'} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hrun
          exact hlen (detRun_running_inv (R.strat ω) M hrun).1
        rw [hempty]
        exact MeasurableSet.empty
    | halted s h' out =>
      by_cases hs : s = k + 1 ∧ h'.length = k + 1
      · rcases hs with ⟨rfl, hlen⟩
        let h := h'.dropLast
        let b := h'.getLast (by intro he; subst he; simp at hlen)
        have hh' : h' = h ++ [b] := (List.dropLast_append_getLast _).symm
        have heq : {ω : R.Coin | detRun (R.strat ω) M (k + 1) = .halted (k + 1) h' out} =
            ({ω : R.Coin | detRun (R.strat ω) M k = .running h} ∩
              ⋃ q : Fin (2 * n) × Fin (2 * n),
                if edgeAnswer M q.1 q.2 = b then {ω | R.strat ω h = .query q.1 q.2} else ∅) ∩
            {ω | R.strat ω h' = .halt out} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
          constructor
          · intro hr1
            simp only [detRun] at hr1
            cases hrk : detRun (R.strat ω) M k with
            | halted s₀ h₀ o₀ =>
              simp only [hrk, RunState.halted.injEq] at hr1
              have hle := (detRun_halted_inv (R.strat ω) M hrk).1
              omega
            | running h₀ =>
              simp only [hrk] at hr1
              rcases detRun_running_inv (R.strat ω) M hrk with ⟨hlen₀, x, y, hSh₀⟩
              simp only [hSh₀] at hr1
              cases hS' : R.strat ω (h₀ ++ [edgeAnswer M x y]) with
              | query _ _ => simp [hS'] at hr1
              | halt o =>
                simp only [hS', RunState.halted.injEq] at hr1
                rcases hr1 with ⟨_, hh_eq, rfl⟩
                have hlenh : h.length = k := by simp [h, hlen]
                have heqh : h₀ = h := List.append_inj_left (hh_eq.trans hh') (by omega)
                have heqb : edgeAnswer M x y = b := by
                  have := List.append_inj_right (hh_eq.trans hh') (by omega)
                  simpa using this
                subst heqh
                refine ⟨⟨rfl, ⟨(x, y), by simp [heqb, hSh₀]⟩⟩, ?_⟩
                rwa [← hh_eq]
          · rintro ⟨⟨hrk, ⟨⟨x, y⟩, hq⟩⟩, hhout⟩
            by_cases heb : edgeAnswer M x y = b
            · simp only [heb, ↓reduceIte, Set.mem_ofPred_eq] at hq
              simp only [detRun, hrk, hq, heb, ← hh', hhout]
            · simp [heb] at hq
        rw [heq]
        refine ((ih (.running h)).inter (MeasurableSet.iUnion fun q => ?_)).inter
          (R.measurable_action h' (.halt out))
        split_ifs
        · exact R.measurable_action h (.query q.1 q.2)
        · exact MeasurableSet.empty
      · by_cases hsk : s ≤ k
        · have heq : {ω : R.Coin | detRun (R.strat ω) M (k + 1) = .halted s h' out} =
              {ω : R.Coin | detRun (R.strat ω) M k = .halted s h' out} := by
            ext ω
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro hr1
              simp only [detRun] at hr1
              cases hrk : detRun (R.strat ω) M k with
              | halted s₀ h₀ o₀ =>
                simp only [hrk] at hr1
                exact hr1
              | running h₀ =>
                simp only [hrk] at hr1
                rcases detRun_running_inv (R.strat ω) M hrk with ⟨_, x, y, hSh₀⟩
                simp only [hSh₀] at hr1
                cases hS' : R.strat ω (h₀ ++ [edgeAnswer M x y]) with
                | query _ _ => simp [hS'] at hr1
                | halt o =>
                  simp only [hS', RunState.halted.injEq] at hr1
                  omega
            · intro hrk
              exact detRun_halted_mono (R.strat ω) M hrk (k + 1) (Nat.le_succ k)
          rw [heq]
          exact ih (.halted s h' out)
        · have hempty : {ω : R.Coin | detRun (R.strat ω) M (k + 1) = .halted s h' out} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hr1
            rcases detRun_halted_inv (R.strat ω) M hr1 with ⟨hle, hlen, _, _⟩
            exact hs ⟨by omega, by omega⟩
          rw [hempty]
          exact MeasurableSet.empty

lemma measurableSet_detQueryAt_eq {m : Model} {n : ℕ} (R : RandStrategy m n) (M : Matching m n)
    (j : ℕ) (q : Fin (2 * n) × Fin (2 * n)) :
    MeasurableSet[R.meas] {ω : R.Coin | detQueryAt (R.strat ω) M j = some q} := by
  letI := R.meas
  have heq : {ω : R.Coin | detQueryAt (R.strat ω) M j = some q} =
      ⋃ f : Fin j → Bool,
        {ω | detRun (R.strat ω) M j = .running (List.ofFn f)} ∩
        {ω | R.strat ω (List.ofFn f) = .query q.1 q.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hq
      unfold detQueryAt at hq
      cases hr : detRun (R.strat ω) M j with
      | halted _ _ _ => simp [hr] at hq
      | running h =>
        simp only [hr] at hq
        cases hSh : R.strat ω h with
        | halt _ => simp [hSh] at hq
        | query x y =>
          simp only [hSh, Option.some.injEq] at hq
          subst hq
          have hlen := (detRun_running_inv (R.strat ω) M hr).1
          refine ⟨fun i => h[i.val]'(by omega), ?_, ?_⟩
          · have hof : List.ofFn (fun i : Fin j => h[i.val]'(by omega)) = h := by
              apply List.ext_getElem (by simp [hlen])
              intro i h1 h2
              simp
            rw [hof]
          · have hof : List.ofFn (fun i : Fin j => h[i.val]'(by omega)) = h := by
              apply List.ext_getElem (by simp [hlen])
              intro i h1 h2
              simp
            rw [hof]
            exact hSh
    · rintro ⟨f, hr, hSf⟩
      simp [detQueryAt, hr, hSf]
  rw [heq]
  exact MeasurableSet.iUnion fun f =>
    (measurableSet_detRun_eq R M j (.running (List.ofFn f))).inter
      (R.measurable_action (List.ofFn f) (.query q.1 q.2))

lemma measurableSet_detQueryAt_isSome {m : Model} {n : ℕ} (R : RandStrategy m n)
    (M : Matching m n) (j : ℕ) :
    MeasurableSet[R.meas] {ω : R.Coin | (detQueryAt (R.strat ω) M j).isSome = true} := by
  letI := R.meas
  have heq : {ω : R.Coin | (detQueryAt (R.strat ω) M j).isSome = true} =
      ⋃ q : Fin (2 * n) × Fin (2 * n), {ω | detQueryAt (R.strat ω) M j = some q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Option.isSome_iff_exists]
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_detQueryAt_eq R M j q

lemma measurable_detCost {m : Model} {n : ℕ} (R : RandStrategy m n) (M : Matching m n) :
    @Measurable R.Coin ENNReal R.meas _ (fun ω => detCost (R.strat ω) M) := by
  letI := R.meas
  unfold detCost
  refine Measurable.ennreal_tsum fun j => ?_
  have heq : (fun ω : R.Coin => if (detQueryAt (R.strat ω) M j).isSome then (1 : ENNReal) else 0) =
      Set.indicator {ω | (detQueryAt (R.strat ω) M j).isSome = true} 1 := by
    funext ω
    simp [Set.indicator]
  rw [heq]
  exact measurable_const.indicator (measurableSet_detQueryAt_isSome R M j)

lemma measurableSet_detReconstructs {m : Model} {n : ℕ} (R : RandStrategy m n)
    (M : Matching m n) :
    MeasurableSet[R.meas] {ω : R.Coin | detReconstructs (R.strat ω) M} := by
  letI := R.meas
  have heq : {ω : R.Coin | detReconstructs (R.strat ω) M} =
      ⋃ (k : ℕ) (s : Fin (k + 1)) (f : Fin s.val → Bool),
        {ω | detRun (R.strat ω) M k = .halted s.val (List.ofFn f) (some M)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, detReconstructs]
    constructor
    · rintro ⟨k, s, h, hr⟩
      rcases detRun_halted_inv (R.strat ω) M hr with ⟨hle, hlen, _, _⟩
      refine ⟨k, ⟨s, Nat.lt_succ_of_le hle⟩, fun i => h[i.val]'(hlen ▸ i.isLt), ?_⟩
      have hof : List.ofFn (fun i : Fin s => h[i.val]'(hlen ▸ i.isLt)) = h := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        simp
      rw [hof]
      exact hr
    · rintro ⟨k, s, f, hr⟩
      exact ⟨k, s.val, List.ofFn f, hr⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun s =>
      MeasurableSet.iUnion fun f =>
        measurableSet_detRun_eq R M k (.halted s.val (List.ofFn f) (some M))

lemma measurableSet_detCleared {m : Model} {n : ℕ} (R : RandStrategy m n) (M : Matching m n) :
    MeasurableSet[R.meas] {ω : R.Coin | detCleared (R.strat ω) M} := by
  letI := R.meas
  have heq : {ω : R.Coin | detCleared (R.strat ω) M} =
      ⋂ x : Fin (2 * n), ⋃ j : ℕ,
        ({ω | detQueryAt (R.strat ω) M j = some (x, M.1 x)} ∪
         {ω | detQueryAt (R.strat ω) M j = some (M.1 x, x)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_union, detCleared]
    constructor
    · intro h x
      rcases h x with ⟨j, ⟨u, v⟩, hq, hmatch⟩
      dsimp only at hmatch
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨j, Or.inl hq⟩
      · exact ⟨j, Or.inr hq⟩
    · intro h x
      rcases h x with ⟨j, h1 | h2⟩
      · exact ⟨j, (x, M.1 x), h1, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, (M.1 x, x), h2, Or.inr ⟨rfl, rfl⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun x =>
    MeasurableSet.iUnion fun j =>
      (measurableSet_detQueryAt_eq R M j (x, M.1 x)).union
        (measurableSet_detQueryAt_eq R M j (M.1 x, x))

/-! ## 6. Main Lower-Bound Theorems (Matching `Challenge.lean`) -/

private lemma measurable_finset_sum_ennreal {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → α → ENNReal) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert b s hb ih =>
    have h1 : Measurable (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Measurable (fun a => ∑ c ∈ s, f c a) :=
      ih (fun c hc => hf c (Finset.mem_insert_of_mem hc))
    have heq : (fun a => ∑ c ∈ insert b s, f c a) = (fun a => f b a + ∑ c ∈ s, f c a) := by
      funext a
      exact Finset.sum_insert hb
    rw [heq]
    exact h1.add h2

private lemma sum_measure_eq_lintegral_sum {m : Model} {n : ℕ} (R : RandStrategy m n)
    (P : DetStrategy m n → Matching m n → Prop)
    (hmeas : ∀ M, MeasurableSet[R.meas] {ω | P (R.strat ω) M}) :
    ∑ M : Matching m n, R.μ {ω | P (R.strat ω) M} =
      ∫⁻ ω, ∑ M : Matching m n,
        Set.indicator {ω' : R.Coin | P (R.strat ω') M} (fun _ => (1 : ENNReal)) ω ∂R.μ := by
  let := R.meas
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun M _ => ?_
    change R.μ {ω | P (R.strat ω) M} =
      ∫⁻ ω, Set.indicator {ω' : R.Coin | P (R.strat ω') M} (1 : R.Coin → ENNReal) ω ∂R.μ
    exact (lintegral_indicator_one (hmeas M)).symm
  · intro M _
    exact (measurable_const (a := (1 : ENNReal))).indicator (hmeas M)

private lemma sum_toReal_eq_toReal_sum_measure {m : Model} {n : ℕ} (R : RandStrategy m n)
    (P : DetStrategy m n → Matching m n → Prop) :
    ENNReal.ofReal (∑ M : Matching m n, (R.μ {ω | P (R.strat ω) M}).toReal) =
      ∑ M : Matching m n, R.μ {ω | P (R.strat ω) M} := by
  letI := R.meas
  letI := R.prob
  rw [ENNReal.ofReal_sum_of_nonneg (fun M _ => ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun M _ => ?_
  exact ENNReal.ofReal_toReal (measure_ne_top R.μ _)

/-- **Expected-cost lower bound (clearing model).** -/
theorem clearing_expected_cost_lower_bound (m : Model) (n : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n) :
    ENNReal.ofReal (uniformClearProb R * AVal m n) ≤ uniformExpectedCost R := by
  letI := R.meas
  letI := R.prob
  have hA0 : 0 ≤ AVal m n := le_of_lt (AVal_pos m hn)
  have hcard_pos : 0 < Fintype.card (Matching m n) := Matching.card_pos m n
  have hcardR : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by exact_mod_cast hcard_pos
  have hcard_ne0 : (Fintype.card (Matching m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hcard_pos
  have hcard_top : (Fintype.card (Matching m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum_le :
      (∑ M : Matching m n, R.μ {ω | detCleared (R.strat ω) M}) * ENNReal.ofReal (AVal m n) ≤
        ∑ M : Matching m n, expectedCostOn R M := by
    have hmeas_sum : Measurable (fun ω => ∑ M : Matching m n,
        Set.indicator {ω' : R.Coin | detCleared (R.strat ω') M} (fun _ => (1 : ENNReal)) ω) :=
      measurable_finset_sum_ennreal Finset.univ _ fun M _ =>
        (measurable_const (a := (1 : ENNReal))).indicator (measurableSet_detCleared R M)
    rw [sum_measure_eq_lintegral_sum R detCleared (measurableSet_detCleared R),
      ← lintegral_mul_const _ hmeas_sum]
    have hcost_sum : ∑ M : Matching m n, expectedCostOn R M =
        ∫⁻ ω, ∑ M : Matching m n, detCost (R.strat ω) M ∂R.μ := by
      unfold expectedCostOn
      exact (lintegral_finsetSum _ fun M _ => measurable_detCost R M).symm
    rw [hcost_sum]
    refine lintegral_mono fun ω => ?_
    rw [Finset.sum_mul]
    have hlhs :
        ∑ M : Matching m n,
          Set.indicator {ω' : R.Coin | detCleared (R.strat ω') M} (fun _ => (1 : ENNReal)) ω *
            ENNReal.ofReal (AVal m n) =
        ∑ M : Matching m n,
          if detCleared (R.strat ω) M then ENNReal.ofReal (AVal m n) else 0 := by
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases h : detCleared (R.strat ω) M <;> simp [Set.indicator, h]
    rw [hlhs]
    exact det_clearing_expected_cost_le (R.strat ω)
  unfold uniformClearProb clearProbOn uniformExpectedCost
  have hrew :
      ENNReal.ofReal
          (((∑ M : Matching m n, (R.μ {ω | detCleared (R.strat ω) M}).toReal) /
            (Fintype.card (Matching m n) : ℝ)) * AVal m n) =
        ((∑ M : Matching m n, R.μ {ω | detCleared (R.strat ω) M}) * ENNReal.ofReal (AVal m n)) /
          (Fintype.card (Matching m n) : ENNReal) := by
    rw [div_mul_eq_mul_div,
      ENNReal.ofReal_div_of_pos hcardR,
      ENNReal.ofReal_mul (Finset.sum_nonneg fun M _ => ENNReal.toReal_nonneg),
      sum_toReal_eq_toReal_sum_measure,
      ENNReal.ofReal_natCast]
  rw [hrew]
  exact ENNReal.div_le_div_right hsum_le _

/-- **Exponential strong converse (clearing model).** -/
theorem clearing_lower_tail (m : Model) (n t : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n)
    (hcap : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
    (ht : (t : ℝ) < AVal m n) :
    uniformClearProb R ≤
      Real.exp (- (AVal m n - (t : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  letI := R.meas
  letI := R.prob
  set bound : ℝ := Real.exp (- (AVal m n - (t : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n))
  have hcard_pos : 0 < Fintype.card (Matching m n) := Matching.card_pos m n
  have hcardR : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by exact_mod_cast hcard_pos
  have hsum_enn :
      ∑ M : Matching m n, R.μ {ω | detCleared (R.strat ω) M} ≤
        ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) := by
    rw [sum_measure_eq_lintegral_sum R detCleared (measurableSet_detCleared R)]
    calc ∫⁻ ω, ∑ M : Matching m n,
            Set.indicator {ω' : R.Coin | detCleared (R.strat ω') M} (fun _ => (1 : ENNReal)) ω ∂R.μ
        ≤ ∫⁻ _ω, ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) ∂R.μ := by
          refine lintegral_mono fun ω => ?_
          have hdet := det_clearing_lower_tail hn (R.strat ω) (hcap ω) ht
          have hlhs :
              ∑ M : Matching m n,
                Set.indicator {ω' : R.Coin | detCleared (R.strat ω') M} (fun _ => (1 : ENNReal)) ω =
              ENNReal.ofReal (∑ M : Matching m n,
                if detCleared (R.strat ω) M then (1 : ℝ) else 0) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun M _ => by split_ifs <;> norm_num)]
            refine Finset.sum_congr rfl fun M _ => ?_
            by_cases h : detCleared (R.strat ω) M <;> simp [Set.indicator, h]
          rw [hlhs]
          exact ENNReal.ofReal_le_ofReal hdet
      _ = ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) := by
          simp [lintegral_const, measure_univ]
  have hsumR :
      ∑ M : Matching m n, clearProbOn R M ≤ (Fintype.card (Matching m n) : ℝ) * bound := by
    have hnonneg : 0 ≤ (Fintype.card (Matching m n) : ℝ) * bound :=
      mul_nonneg (le_of_lt hcardR) (le_of_lt (Real.exp_pos _))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_ofReal hnonneg,
      ← sum_toReal_eq_toReal_sum_measure R detCleared,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => ENNReal.toReal_nonneg)] at hle
    exact hle
  unfold uniformClearProb
  exact (div_le_iff₀ hcardR).mpr (by linarith)

/-- **Expected-cost lower bound (reconstruction model).** -/
theorem reconstruction_expected_cost_lower_bound (m : Model) (n : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n) :
    ENNReal.ofReal (uniformReconstructProb R * AVal m n) ≤
      uniformExpectedCost R + (n : ENNReal) := by
  letI := R.meas
  letI := R.prob
  have hcard_pos : 0 < Fintype.card (Matching m n) := Matching.card_pos m n
  have hcardR : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by exact_mod_cast hcard_pos
  have hcard_ne0 : (Fintype.card (Matching m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hcard_pos
  have hcard_top : (Fintype.card (Matching m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum_le :
      (∑ M : Matching m n, R.μ {ω | detReconstructs (R.strat ω) M}) * ENNReal.ofReal (AVal m n) ≤
        (∑ M : Matching m n, expectedCostOn R M) +
          (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal) := by
    have hmeas_sum : Measurable (fun ω => ∑ M : Matching m n,
        Set.indicator {ω' : R.Coin | detReconstructs (R.strat ω') M} (fun _ => (1 : ENNReal)) ω) :=
      measurable_finset_sum_ennreal Finset.univ _ fun M _ =>
        (measurable_const (a := (1 : ENNReal))).indicator (measurableSet_detReconstructs R M)
    rw [sum_measure_eq_lintegral_sum R detReconstructs (measurableSet_detReconstructs R),
      ← lintegral_mul_const _ hmeas_sum]
    have hcost_sum :
        (∑ M : Matching m n, expectedCostOn R M) +
          (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal) =
        ∫⁻ ω, ((∑ M : Matching m n, detCost (R.strat ω) M) +
          (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal)) ∂R.μ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      unfold expectedCostOn
      rw [lintegral_finsetSum _ fun M _ => measurable_detCost R M]
    rw [hcost_sum]
    refine lintegral_mono fun ω => ?_
    rw [Finset.sum_mul]
    have hlhs :
        ∑ M : Matching m n,
          Set.indicator {ω' : R.Coin | detReconstructs (R.strat ω') M} (fun _ => (1 : ENNReal)) ω *
            ENNReal.ofReal (AVal m n) =
        ∑ M : Matching m n,
          if detReconstructs (R.strat ω) M then ENNReal.ofReal (AVal m n) else 0 := by
      refine Finset.sum_congr rfl fun M _ => ?_
      by_cases h : detReconstructs (R.strat ω) M <;> simp [Set.indicator, h]
    rw [hlhs]
    exact det_reconstruction_expected_cost_le (R.strat ω)
  unfold uniformReconstructProb reconstructProbOn uniformExpectedCost
  have hrew :
      ENNReal.ofReal
          (((∑ M : Matching m n, (R.μ {ω | detReconstructs (R.strat ω) M}).toReal) /
            (Fintype.card (Matching m n) : ℝ)) * AVal m n) =
        ((∑ M : Matching m n, R.μ {ω | detReconstructs (R.strat ω) M}) *
            ENNReal.ofReal (AVal m n)) /
          (Fintype.card (Matching m n) : ENNReal) := by
    rw [div_mul_eq_mul_div,
      ENNReal.ofReal_div_of_pos hcardR,
      ENNReal.ofReal_mul (Finset.sum_nonneg fun M _ => ENNReal.toReal_nonneg),
      sum_toReal_eq_toReal_sum_measure,
      ENNReal.ofReal_natCast]
  rw [hrew]
  calc ((∑ M : Matching m n, R.μ {ω | detReconstructs (R.strat ω) M}) *
            ENNReal.ofReal (AVal m n)) /
          (Fintype.card (Matching m n) : ENNReal)
      ≤ ((∑ M : Matching m n, expectedCostOn R M) +
            (Fintype.card (Matching m n) : ENNReal) * (n : ENNReal)) /
          (Fintype.card (Matching m n) : ENNReal) :=
        ENNReal.div_le_div_right hsum_le _
    _ = (∑ M : Matching m n, expectedCostOn R M) / (Fintype.card (Matching m n) : ENNReal) +
          ((Fintype.card (Matching m n) : ENNReal) * (n : ENNReal)) /
            (Fintype.card (Matching m n) : ENNReal) :=
        ENNReal.add_div
    _ = (∑ M : Matching m n, expectedCostOn R M) / (Fintype.card (Matching m n) : ENNReal) +
          (n : ENNReal) := by
        rw [mul_comm (Fintype.card (Matching m n) : ENNReal) (n : ENNReal),
          ENNReal.mul_div_cancel_right hcard_ne0 hcard_top]

/-- **Exponential strong converse (reconstruction model).** -/
theorem reconstruction_lower_tail (m : Model) (n t : ℕ) (hn : 1 ≤ n)
    (R : RandStrategy m n)
    (hcap : ∀ ω M, detCost (R.strat ω) M ≤ (t : ENNReal))
    (ht : (t : ℝ) + (n : ℝ) < AVal m n) :
    uniformReconstructProb R ≤
      Real.exp (- (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  letI := R.meas
  letI := R.prob
  set bound : ℝ := Real.exp (- (AVal m n - (t : ℝ) - (n : ℝ)) ^ 2 / (2 * (n : ℝ) * AVal m n))
  have hcard_pos : 0 < Fintype.card (Matching m n) := Matching.card_pos m n
  have hcardR : (0 : ℝ) < (Fintype.card (Matching m n) : ℝ) := by exact_mod_cast hcard_pos
  have hsum_enn :
      ∑ M : Matching m n, R.μ {ω | detReconstructs (R.strat ω) M} ≤
        ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) := by
    rw [sum_measure_eq_lintegral_sum R detReconstructs (measurableSet_detReconstructs R)]
    calc ∫⁻ ω, ∑ M : Matching m n,
            Set.indicator {ω' : R.Coin | detReconstructs (R.strat ω') M} (fun _ => (1 : ENNReal)) ω ∂R.μ
        ≤ ∫⁻ _ω, ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) ∂R.μ := by
          refine lintegral_mono fun ω => ?_
          have hdet := det_reconstruction_lower_tail hn (R.strat ω) (hcap ω) ht
          have hlhs :
              ∑ M : Matching m n,
                Set.indicator {ω' : R.Coin | detReconstructs (R.strat ω') M} (fun _ => (1 : ENNReal)) ω =
              ENNReal.ofReal (∑ M : Matching m n,
                if detReconstructs (R.strat ω) M then (1 : ℝ) else 0) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun M _ => by split_ifs <;> norm_num)]
            refine Finset.sum_congr rfl fun M _ => ?_
            by_cases h : detReconstructs (R.strat ω) M <;> simp [Set.indicator, h]
          rw [hlhs]
          exact ENNReal.ofReal_le_ofReal hdet
      _ = ENNReal.ofReal ((Fintype.card (Matching m n) : ℝ) * bound) := by
          simp [lintegral_const, measure_univ]
  have hsumR :
      ∑ M : Matching m n, reconstructProbOn R M ≤ (Fintype.card (Matching m n) : ℝ) * bound := by
    have hnonneg : 0 ≤ (Fintype.card (Matching m n) : ℝ) * bound :=
      mul_nonneg (le_of_lt hcardR) (le_of_lt (Real.exp_pos _))
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_ofReal hnonneg,
      ← sum_toReal_eq_toReal_sum_measure R detReconstructs,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun M _ => ENNReal.toReal_nonneg)] at hle
    exact hle
  unfold uniformReconstructProb
  exact (div_le_iff₀ hcardR).mpr (by linarith)

end MatchingQueryComplexity
