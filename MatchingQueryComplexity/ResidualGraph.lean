/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity.Analytics
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sigma

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Residual Graph, Switching Inequality, and One-Step Potential Drift

Formalizes the combinatorial core of the lower bound:
1. Basic properties of `allowedPair` and `Matching m n`, including non-emptiness.
2. Canonical unordered edges `mkEdge` and transcript-driven residual states `ResState m n`
   (deleting edges only on actual distinct negative queries, retaining logically impossible
   unqueried edges, and removing vertices only on positive queries).
3. The 4-cycle switching injection (`switch_inequality`): for every fresh allowed edge
   `(x, y)` in a well-formed residual graph, `hits * (k_r - D) ≤ feasible`.
4. The potential `F = A_r - d / 2` and, for well-formed residual states with feasible set
   `C`, the truncated drop `X = max(0, F_old - F_new)` (in `[0, n]` for `n ≥ 1`), one-step
   drift bound `∑_{M ∈ C} X(M) ≤ |C|`, and, for `n ≥ 1` and `l ≥ 0`, one-step conditional
   MGF bound `∑_{M ∈ C} exp(l X(M) / n) ≤ |C| exp((e^l - 1) / n)`.
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators

/-! ## 1. Allowed Pairs and Perfect Matchings -/

lemma allowedPair_symm (m : Model) {n : ℕ} (x y : Fin (2 * n)) :
    allowedPair m x y = allowedPair m y x := by
  cases m with
  | knownSides =>
    simp [allowedPair, bne_comm]
  | unrestricted =>
    simp only [allowedPair, decide_eq_decide]
    exact ne_comm

lemma allowedPair_self (m : Model) {n : ℕ} (x : Fin (2 * n)) :
    allowedPair m x x = false := by
  cases m <;> simp [allowedPair]

lemma allowedPair_ne {m : Model} {n : ℕ} {x y : Fin (2 * n)}
    (h : allowedPair m x y = true) : x ≠ y := by
  intro heq
  subst heq
  rw [allowedPair_self] at h
  exact Bool.false_ne_true h

lemma allowedPair_trans_mate {m : Model} {n : ℕ} {x y z w : Fin (2 * n)}
    (hxy : allowedPair m x y = true) (hxz : allowedPair m x z = true)
    (hzw : allowedPair m z w = true) (hyw : y ≠ w) :
    allowedPair m y w = true := by
  cases m with
  | knownSides =>
    simp only [allowedPair, bne_iff_ne, ne_eq] at hxy hxz hzw ⊢
    cases hx : decide (x.val < n) <;>
      cases hy : decide (y.val < n) <;>
      cases hz : decide (z.val < n) <;>
      cases hw : decide (w.val < n) <;>
      simp_all
  | unrestricted =>
    simp [allowedPair, hyw]

lemma Matching.invol {m : Model} {n : ℕ} (M : Matching m n) (x : Fin (2 * n)) :
    M.1 (M.1 x) = x :=
  M.2.1 x

lemma Matching.allowed {m : Model} {n : ℕ} (M : Matching m n) (x : Fin (2 * n)) :
    allowedPair m x (M.1 x) = true :=
  M.2.2 x

lemma Matching.ne_mate {m : Model} {n : ℕ} (M : Matching m n) (x : Fin (2 * n)) :
    x ≠ M.1 x :=
  allowedPair_ne (M.allowed x)

lemma Matching.mate_eq_iff {m : Model} {n : ℕ} (M : Matching m n) (x y : Fin (2 * n)) :
    M.1 x = y ↔ M.1 y = x := by
  constructor <;> intro h
  · rw [← h, M.invol]
  · rw [← h, M.invol]

lemma Matching.injective {m : Model} {n : ℕ} (M : Matching m n) :
    Function.Injective M.1 := by
  intro a b hab
  have := congrArg M.1 hab
  simpa [M.invol] using this

lemma edgeAnswer_symm {m : Model} {n : ℕ} (M : Matching m n) (x y : Fin (2 * n)) :
    edgeAnswer M x y = edgeAnswer M y x := by
  simp only [edgeAnswer, decide_eq_decide]
  exact M.mate_eq_iff x y

/-- Canonical matching pairing `i` with `i + n` for `i < n`. -/
def defaultMatching (m : Model) (n : ℕ) : Matching m n :=
  ⟨fun x =>
      if h : x.val < n then ⟨x.val + n, by omega⟩ else ⟨x.val - n, by omega⟩,
   ⟨fun x => by
      by_cases h : x.val < n
      · simp only [h, ↓reduceDIte]
        have h2 : ¬ x.val + n < n := by omega
        simp only [h2, ↓reduceDIte]
        ext
        simp
      · simp only [h, ↓reduceDIte]
        have h2 : x.val - n < n := by omega
        simp only [h2, ↓reduceDIte]
        ext
        simp only
        omega,
    fun x => by
      cases m with
      | knownSides =>
        by_cases h : x.val < n
        · simp only [h, ↓reduceDIte, allowedPair, decide_true]
          have h2 : ¬ x.val + n < n := by omega
          simp [h2]
        · simp only [h, ↓reduceDIte, allowedPair, decide_false]
          have h2 : x.val - n < n := by omega
          simp [h2]
      | unrestricted =>
        by_cases h : x.val < n
        · simp only [h, ↓reduceDIte, allowedPair, decide_eq_true_eq]
          intro heq
          have := congrArg Fin.val heq
          simp only at this
          omega
        · simp only [h, ↓reduceDIte, allowedPair, decide_eq_true_eq]
          intro heq
          have := congrArg Fin.val heq
          simp only at this
          omega⟩⟩

lemma Matching.nonempty (m : Model) (n : ℕ) : Nonempty (Matching m n) :=
  ⟨defaultMatching m n⟩

lemma Matching.card_pos (m : Model) (n : ℕ) : 0 < Fintype.card (Matching m n) :=
  Fintype.card_pos_iff.mpr (Matching.nonempty m n)

/-! ## 2. Canonical Unordered Edges -/

/-- Canonical orientation of an unordered vertex pair `{x, y}`. -/
def mkEdge {n : ℕ} (x y : Fin (2 * n)) : Fin (2 * n) × Fin (2 * n) :=
  if x ≤ y then (x, y) else (y, x)

lemma mkEdge_symm {n : ℕ} (x y : Fin (2 * n)) : mkEdge x y = mkEdge y x := by
  unfold mkEdge
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · have heq : x = y := le_antisymm hxy hyx
      subst heq
      simp
    · simp [hxy, hyx]
  · have hyx : y ≤ x := le_of_not_ge hxy
    simp [hxy, hyx]

lemma mkEdge_idem {n : ℕ} (x y : Fin (2 * n)) :
    mkEdge (mkEdge x y).1 (mkEdge x y).2 = mkEdge x y := by
  unfold mkEdge
  by_cases hxy : x ≤ y
  · simp [hxy]
  · have hyx : y ≤ x := le_of_not_ge hxy
    simp [hxy, hyx]

lemma mkEdge_eq_iff {n : ℕ} {x y u v : Fin (2 * n)} :
    mkEdge x y = mkEdge u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold mkEdge
  constructor
  · intro h
    by_cases h1 : x ≤ y <;> by_cases h2 : u ≤ v <;>
      simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkEdge_symm x y

lemma mkEdge_endpoints {n : ℕ} (x y : Fin (2 * n)) :
    ((mkEdge x y).1 = x ∧ (mkEdge x y).2 = y) ∨
    ((mkEdge x y).1 = y ∧ (mkEdge x y).2 = x) := by
  unfold mkEdge
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

lemma mkEdge_mem_pair {n : ℕ} (x y : Fin (2 * n)) :
    (mkEdge x y).1 = x ∨ (mkEdge x y).2 = x := by
  rcases mkEdge_endpoints x y with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

lemma mkEdge_mate_iff {m : Model} {n : ℕ} (M : Matching m n) (x y : Fin (2 * n)) :
    M.1 (mkEdge x y).1 = (mkEdge x y).2 ↔ M.1 x = y := by
  rcases mkEdge_endpoints x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, M.mate_eq_iff]

lemma mkEdge_allowed {m : Model} {n : ℕ} {x y : Fin (2 * n)} :
    allowedPair m (mkEdge x y).1 (mkEdge x y).2 = allowedPair m x y := by
  rcases mkEdge_endpoints x y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, allowedPair_symm]

/-! ## 3. Residual Graph State and Transcript Invariants -/

/-- Transcript-driven residual graph state: active vertices, positively confirmed
matched pairs, and distinct negatively queried active allowed edges. -/
structure ResState (m : Model) (n : ℕ) where
  active : Finset (Fin (2 * n))
  posPairs : Finset (Fin (2 * n) × Fin (2 * n))
  deleted : Finset (Fin (2 * n) × Fin (2 * n))

/-- Initial residual graph before any queries: all `2n` vertices active, no edges deleted. -/
def ResState.init (m : Model) (n : ℕ) : ResState m n :=
  ⟨Finset.univ, ∅, ∅⟩

/-- Whether query `(x, y)` is a fresh allowed edge between active vertices. -/
def ResState.isFresh {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n)) : Bool :=
  decide (x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧ mkEdge x y ∉ st.deleted)

/-- Update residual graph after querying `(x, y)` and receiving oracle answer `ans`. -/
def ResState.step {m : Model} {n : ℕ} (st : ResState m n)
    (x y : Fin (2 * n)) (ans : Bool) : ResState m n :=
  if st.isFresh x y then
    if ans then
      ⟨(st.active.erase x).erase y,
       insert (mkEdge x y) st.posPairs,
       st.deleted.filter (fun e => e.1 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ x ∧ e.2 ≠ y)⟩
    else
      ⟨st.active, st.posPairs, insert (mkEdge x y) st.deleted⟩
  else
    st

/-- Matching `M` is consistent with residual state `st` iff it contains every positive pair
and avoids every deleted edge. -/
def ResState.consistent {m : Model} {n : ℕ} (st : ResState m n) (M : Matching m n) : Prop :=
  (∀ p ∈ st.posPairs, M.1 p.1 = p.2) ∧ (∀ e ∈ st.deleted, M.1 e.1 ≠ e.2)

instance ResState.decidableConsistent {m : Model} {n : ℕ} (st : ResState m n) :
    DecidablePred st.consistent := fun M => by
  unfold ResState.consistent
  infer_instance

/-- The finite set of all perfect matchings consistent with residual state `st`. -/
def ResState.feasible {m : Model} {n : ℕ} (st : ResState m n) : Finset (Matching m n) :=
  Finset.univ.filter st.consistent

/-- Well-formedness invariant maintained across every transcript step. -/
structure ResState.WF {m : Model} {n : ℕ} (st : ResState m n) : Prop where
  pos_valid : ∀ p ∈ st.posPairs,
    allowedPair m p.1 p.2 = true ∧ p.1 ∉ st.active ∧ p.2 ∉ st.active ∧ p = mkEdge p.1 p.2
  inactive_paired : ∀ v : Fin (2 * n), v ∉ st.active →
    ∃ p ∈ st.posPairs, p.1 = v ∨ p.2 = v
  del_valid : ∀ e ∈ st.deleted,
    e.1 ∈ st.active ∧ e.2 ∈ st.active ∧ allowedPair m e.1 e.2 = true ∧ e = mkEdge e.1 e.2
  active_even : Even st.active.card

lemma ResState.wf_init (m : Model) (n : ℕ) : (ResState.init m n).WF where
  pos_valid := by simp [ResState.init]
  inactive_paired := by simp [ResState.init]
  del_valid := by simp [ResState.init]
  active_even := by
    simp only [ResState.init, Finset.card_univ, Fintype.card_fin]
    exact ⟨n, by omega⟩

lemma ResState.WF.step {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    (x y : Fin (2 * n)) (ans : Bool) : (st.step x y ans).WF := by
  unfold ResState.step
  by_cases hf : st.isFresh x y = true
  · simp only [hf, ↓reduceIte]
    have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
        mkEdge x y ∉ st.deleted := by
      simpa [ResState.isFresh] using hf
    rcases hspec with ⟨hx, hy, hall, hndel⟩
    have hxy : x ≠ y := allowedPair_ne hall
    cases ans with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hwf.pos_valid, hwf.inactive_paired, ?_, hwf.active_even⟩
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · refine ⟨?_, ?_, ?_, (mkEdge_idem x y).symm⟩
        · rcases mkEdge_endpoints x y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1, hx, hy]
        · rcases mkEdge_endpoints x y with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2, hx, hy]
        · rw [mkEdge_allowed]; exact hall
      · exact hwf.del_valid e he
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · refine ⟨by rw [mkEdge_allowed]; exact hall, ?_, ?_, (mkEdge_idem x y).symm⟩
          · rcases mkEdge_endpoints x y with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
          · rcases mkEdge_endpoints x y with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]
        · rcases hwf.pos_valid p hp with ⟨ha, h1, h2, hc⟩
          exact ⟨ha, fun hm => h1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)),
            fun hm => h2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)), hc⟩
      · intro v hv
        by_cases hvx : v = x
        · subst hvx
          exact ⟨mkEdge v y, Finset.mem_insert_self _ _, mkEdge_mem_pair v y⟩
        · by_cases hvy : v = y
          · subst hvy
            refine ⟨mkEdge x v, Finset.mem_insert_self _ _, ?_⟩
            rw [mkEdge_symm]
            exact mkEdge_mem_pair v x
          · have hvold : v ∉ st.active := by
              intro hmem
              exact hv (Finset.mem_erase.mpr ⟨hvy, Finset.mem_erase.mpr ⟨hvx, hmem⟩⟩)
            rcases hwf.inactive_paired v hvold with ⟨p, hp, hvp⟩
            exact ⟨p, Finset.mem_insert_of_mem hp, hvp⟩
      · intro e he
        rw [Finset.mem_filter] at he
        rcases he with ⟨hedel, hne1, hne2, hne3, hne4⟩
        rcases hwf.del_valid e hedel with ⟨h1, h2, ha, hc⟩
        exact ⟨Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, h1⟩⟩,
          Finset.mem_erase.mpr ⟨hne4, Finset.mem_erase.mpr ⟨hne3, h2⟩⟩, ha, hc⟩
      · rcases hwf.active_even with ⟨r, hr⟩
        have hy' : y ∈ st.active.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
        have hc1 : (st.active.erase x).card = st.active.card - 1 :=
          Finset.card_erase_of_mem hx
        have hc2 : ((st.active.erase x).erase y).card = (st.active.erase x).card - 1 :=
          Finset.card_erase_of_mem hy'
        have hge2 : 2 ≤ st.active.card := by
          have hpair : ({x, y} : Finset (Fin (2 * n))) ⊆ st.active := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard2 : ({x, y} : Finset (Fin (2 * n))).card = 2 := Finset.card_pair hxy
          linarith [Finset.card_le_card hpair]
        refine ⟨r - 1, ?_⟩
        dsimp only
        omega
  · simp [hf, hwf]

lemma ResState.WF.mate_mem_active {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    {M : Matching m n} (hM : st.consistent M) {v : Fin (2 * n)} (hv : v ∈ st.active) :
    M.1 v ∈ st.active := by
  by_contra hnot
  rcases hwf.inactive_paired (M.1 v) hnot with ⟨p, hp, h1 | h2⟩
  · have hmp : M.1 p.1 = p.2 := hM.1 p hp
    rw [h1, M.invol] at hmp
    have hp2 : p.2 ∉ st.active := (hwf.pos_valid p hp).2.2.1
    rw [← hmp] at hp2
    exact hp2 hv
  · have hmp : M.1 p.1 = p.2 := hM.1 p hp
    rw [h2, M.mate_eq_iff, M.invol] at hmp
    have hp1 : p.1 ∉ st.active := (hwf.pos_valid p hp).2.1
    rw [← hmp] at hp1
    exact hp1 hv

lemma ResState.WF.inactive_mate_eq {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    {M₁ M₂ : Matching m n} (hM₁ : st.consistent M₁) (hM₂ : st.consistent M₂)
    {v : Fin (2 * n)} (hv : v ∉ st.active) : M₁.1 v = M₂.1 v := by
  rcases hwf.inactive_paired v hv with ⟨p, hp, rfl | rfl⟩
  · rw [hM₁.1 p hp, hM₂.1 p hp]
  · have h1 : M₁.1 p.2 = p.1 := (M₁.mate_eq_iff p.1 p.2).mp (hM₁.1 p hp)
    have h2 : M₂.1 p.2 = p.1 := (M₂.mate_eq_iff p.1 p.2).mp (hM₂.1 p hp)
    rw [h1, h2]

/-- Redundant queries have a constant oracle answer across all feasible matchings. -/
lemma ResState.WF.redundant_answer_const {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    {x y : Fin (2 * n)} (hnotfresh : st.isFresh x y = false)
    {M₁ M₂ : Matching m n} (hM₁ : st.consistent M₁) (hM₂ : st.consistent M₂) :
    edgeAnswer M₁ x y = edgeAnswer M₂ x y := by
  have hnot : ¬ (x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
      mkEdge x y ∉ st.deleted) := by
    simpa [ResState.isFresh] using hnotfresh
  by_cases hx : x ∈ st.active
  · by_cases hy : y ∈ st.active
    · by_cases hall : allowedPair m x y = true
      · have hdel : mkEdge x y ∈ st.deleted := by
          by_contra hnd
          exact hnot ⟨hx, hy, hall, hnd⟩
        have h1 : M₁.1 x ≠ y := by
          intro heq
          exact hM₁.2 (mkEdge x y) hdel ((mkEdge_mate_iff M₁ x y).mpr heq)
        have h2 : M₂.1 x ≠ y := by
          intro heq
          exact hM₂.2 (mkEdge x y) hdel ((mkEdge_mate_iff M₂ x y).mpr heq)
        simp [edgeAnswer, h1, h2]
      · have h1 : M₁.1 x ≠ y := by
          intro heq
          have ha := M₁.allowed x
          rw [heq] at ha
          exact hall ha
        have h2 : M₂.1 x ≠ y := by
          intro heq
          have ha := M₂.allowed x
          rw [heq] at ha
          exact hall ha
        simp [edgeAnswer, h1, h2]
    · have hmate : M₁.1 y = M₂.1 y := hwf.inactive_mate_eq hM₁ hM₂ hy
      rw [edgeAnswer_symm M₁, edgeAnswer_symm M₂]
      simp [edgeAnswer, hmate]
  · have hmate : M₁.1 x = M₂.1 x := hwf.inactive_mate_eq hM₁ hM₂ hx
    simp [edgeAnswer, hmate]

/-- Forward half of the one-step update: the answer that `M` itself gives keeps `M` consistent.
For fresh queries `ResState.WF.consistent_of_step` gives the converse. -/
lemma ResState.WF.consistent_step_iff {m : Model} {n : ℕ} {st : ResState m n} (_hwf : st.WF)
    {x y : Fin (2 * n)} {ans : Bool} {M : Matching m n}
    (hstep : st.consistent M ∧ edgeAnswer M x y = ans) :
    (st.step x y ans).consistent M := by
  rcases hstep with ⟨hM, hans⟩
  unfold ResState.step
  by_cases hf : st.isFresh x y = true
  · simp only [hf, ↓reduceIte]
    cases ans with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hM.1, ?_⟩
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · intro hmeq
        have hxy : M.1 x = y := (mkEdge_mate_iff M x y).mp hmeq
        simp [edgeAnswer, hxy] at hans
      · exact hM.2 e he
    | true =>
      simp only [↓reduceIte]
      have hxy : M.1 x = y := by simpa [edgeAnswer] using hans
      refine ⟨?_, ?_⟩
      · intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact (mkEdge_mate_iff M x y).mpr hxy
        · exact hM.1 p hp
      · intro e he
        exact hM.2 e (Finset.mem_filter.mp he).1
  · simp [hf, hM]

lemma ResState.WF.consistent_of_step {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    {x y : Fin (2 * n)} {ans : Bool}
    (hf : st.isFresh x y = true) {M : Matching m n}
    (hM' : (st.step x y ans).consistent M) :
    st.consistent M ∧ edgeAnswer M x y = ans := by
  unfold ResState.step at hM'
  simp only [hf, ↓reduceIte] at hM'
  cases ans with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hM'
    have hnd : M.1 (mkEdge x y).1 ≠ (mkEdge x y).2 := hM'.2 (mkEdge x y) (Finset.mem_insert_self _ _)
    have hxy : M.1 x ≠ y := fun h => hnd ((mkEdge_mate_iff M x y).mpr h)
    refine ⟨⟨hM'.1, fun e he => hM'.2 e (Finset.mem_insert_of_mem he)⟩, ?_⟩
    simp [edgeAnswer, hxy]
  | true =>
    simp only [↓reduceIte] at hM'
    have hxy : M.1 x = y :=
      (mkEdge_mate_iff M x y).mp (hM'.1 (mkEdge x y) (Finset.mem_insert_self _ _))
    have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
        mkEdge x y ∉ st.deleted := by
      simpa [ResState.isFresh] using hf
    have hndel : mkEdge x y ∉ st.deleted := hspec.2.2.2
    refine ⟨⟨fun p hp => hM'.1 p (Finset.mem_insert_of_mem hp), ?_⟩, by simp [edgeAnswer, hxy]⟩
    intro e he
    by_cases htouch : e.1 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ x ∧ e.2 ≠ y
    · exact hM'.2 e (Finset.mem_filter.mpr ⟨he, htouch⟩)
    · intro hmeq
      have hcanon : e = mkEdge e.1 e.2 := (hwf.del_valid e he).2.2.2
      have hne_xy : e ≠ mkEdge x y := fun h => hndel (h ▸ he)
      rcases not_and_or.mp htouch with h1 | hrest
      · have hx1 : e.1 = x := not_ne_iff.mp h1
        have hy2 : e.2 = y := by rw [← hmeq, hx1, hxy]
        exact hne_xy (by rw [hcanon, hx1, hy2])
      · rcases not_and_or.mp hrest with h2 | hrest2
        · have hy1 : e.1 = y := not_ne_iff.mp h2
          have hx2 : e.2 = x := by rw [← hmeq, hy1, (M.mate_eq_iff x y).mp hxy]
          exact hne_xy (by rw [hcanon, hy1, hx2, mkEdge_symm])
        · rcases not_and_or.mp hrest2 with h3 | h4
          · have hx2 : e.2 = x := not_ne_iff.mp h3
            have hy1 : e.1 = y := by
              have := (M.mate_eq_iff e.1 e.2).mp hmeq
              rw [hx2, hxy] at this
              exact this.symm
            exact hne_xy (by rw [hcanon, hy1, hx2, mkEdge_symm])
          · have hy2 : e.2 = y := not_ne_iff.mp h4
            have hx1 : e.1 = x := by
              have := (M.mate_eq_iff e.1 e.2).mp hmeq
              rw [hy2, (M.mate_eq_iff x y).mp hxy] at this
              exact this.symm
            exact hne_xy (by rw [hcanon, hx1, hy2])

/-! ## 4. Active Mate Counts and the 4-Cycle Switching Injection -/

/-- Count of allowed active mates of an active vertex, before deleted edges are excluded. The
proof uses the consistent matching `M` to balance the two sides in the known-sides model. -/
lemma ResState.WF.active_mates_card {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    {M : Matching m n} (hM : st.consistent M) {x : Fin (2 * n)} (hx : x ∈ st.active) :
    (st.active.filter (fun z => allowedPair m x z = true)).card =
      kVal m (st.active.card / 2) := by
  rcases hwf.active_even with ⟨r, hr⟩
  have hdiv : st.active.card / 2 = r := by omega
  have hrpos : 1 ≤ r := by
    have hne : x ≠ M.1 x := M.ne_mate x
    have hmx : M.1 x ∈ st.active := hwf.mate_mem_active hM hx
    have hpair : ({x, M.1 x} : Finset (Fin (2 * n))) ⊆ st.active := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2 : 2 ≤ st.active.card := by
      have := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at this
      exact this
    omega
  rw [hdiv]
  cases m with
  | unrestricted =>
    rw [kVal_unrestricted hrpos]
    have hfilt : st.active.filter (fun z => allowedPair .unrestricted x z = true) =
        st.active.erase x := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, allowedPair, decide_eq_true_eq]
      exact ⟨fun ⟨hz, hne⟩ => ⟨hne.symm, hz⟩, fun ⟨hne, hz⟩ => ⟨hz, hne.symm⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hx]
    omega
  | knownSides =>
    rw [kVal_knownSides hrpos]
    let L := st.active.filter (fun z => z.val < n)
    let R := st.active.filter (fun z => ¬ z.val < n)
    have hLR_sum : L.card + R.card = st.active.card :=
      Finset.card_filter_add_card_filter_not (s := st.active) (p := fun z => z.val < n)
    have hLR_eq : L.card = R.card := by
      refine Finset.card_bij (fun z _ => M.1 z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨hwf.mate_mem_active hM hz.1, ?_⟩
        have hall := M.allowed z
        simp [allowedPair, hz.2] at hall
        exact Nat.not_lt.mpr hall
      · intro z₁ _ z₂ _ h
        exact M.injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨M.1 w, ?_, M.invol w⟩
        rw [Finset.mem_filter]
        refine ⟨hwf.mate_mem_active hM hw.1, ?_⟩
        have hall := M.allowed w
        simp [allowedPair, hw.2] at hall
        exact hall
    have hLcard : L.card = r := by omega
    have hRcard : R.card = r := by omega
    by_cases hxn : x.val < n
    · have hfilt : st.active.filter (fun z => allowedPair .knownSides x z = true) = R := by
        ext z
        simp [allowedPair, R, hxn]
      rw [hfilt, hRcard]
    · have hfilt : st.active.filter (fun z => allowedPair .knownSides x z = true) = L := by
        ext z
        simp [allowedPair, L, hxn]
      rw [hfilt, hLcard]

/-- Deleted active edges incident to vertex `v`. -/
def delAt {m : Model} {n : ℕ} (st : ResState m n) (v : Fin (2 * n)) :
    Finset (Fin (2 * n) × Fin (2 * n)) :=
  st.deleted.filter (fun e => e.1 = v ∨ e.2 = v)

/-- Sum `D = m_x + m_y` of missing degrees at `x` and `y` in the residual graph. -/
def missingSum {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n)) : ℕ :=
  (delAt st x).card + (delAt st y).card

/-- Feasible matchings in `st` that match `x` with `y` (hits). -/
def resHits {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n)) :
    Finset (Matching m n) :=
  st.feasible.filter (fun M => M.1 x = y)

/-- Feasible matchings in `st` that do not match `x` with `y` (misses). -/
def resMisses {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n)) :
    Finset (Matching m n) :=
  st.feasible.filter (fun M => M.1 x ≠ y)

/-- 4-cycle swap replacing `{x, y}` and `{z, M(z)}` with `{x, z}` and `{y, M(z)}`. -/
def switchMatching {m : Model} {n : ℕ} (M : Matching m n) (x y z : Fin (2 * n))
    (hxy : M.1 x = y) (hxz : allowedPair m x z = true) (hzy : z ≠ y) : Matching m n :=
  let w := M.1 z
  have hne_xy : x ≠ y := by rw [← hxy]; exact M.ne_mate x
  have hne_xz : x ≠ z := allowedPair_ne hxz
  have hne_zw : z ≠ w := M.ne_mate z
  have hne_xw : x ≠ w := by
    intro h
    have : M.1 x = M.1 w := congrArg M.1 h
    rw [hxy, show M.1 w = z from M.invol z] at this
    exact hzy this.symm
  have hne_yw : y ≠ w := by
    intro h
    have : M.1 y = M.1 w := congrArg M.1 h
    rw [(M.mate_eq_iff x y).mp hxy, show M.1 w = z from M.invol z] at this
    exact hne_xz this
  have hallow_xy : allowedPair m x y = true := hxy ▸ M.allowed x
  have hallow_zw : allowedPair m z w = true := M.allowed z
  have hallow_yw : allowedPair m y w = true :=
    allowedPair_trans_mate hallow_xy hxz hallow_zw hne_yw
  ⟨fun u =>
      if u = x then z
      else if u = z then x
      else if u = y then w
      else if u = w then y
      else M.1 u,
   ⟨fun u => by
      by_cases h1 : u = x
      · subst h1; simp [hne_xz.symm]
      · by_cases h2 : u = z
        · subst h2; simp [hne_xz.symm]
        · by_cases h3 : u = y
          · subst h3; simp [hne_xy.symm, hzy.symm, hne_xw.symm, hne_zw.symm, hne_yw.symm]
          · by_cases h4 : u = w
            · subst h4; simp [hne_xw.symm, hne_zw.symm, hne_yw.symm, hne_xy.symm, hzy.symm]
            · have hm1 : M.1 u ≠ x := fun h => h3 (by rw [← hxy, ← h, M.invol])
              have hm2 : M.1 u ≠ z := fun h => h4 (by dsimp only [w]; rw [← h, M.invol])
              have hm3 : M.1 u ≠ y := fun h => h1 (by rw [← (M.mate_eq_iff x y).mp hxy, ← h, M.invol])
              have hm4 : M.1 u ≠ w := fun h => h2 (by
                have h' := congrArg M.1 h
                rw [M.invol] at h'
                exact h'.trans (M.invol z))
              simp [h1, h2, h3, h4, hm1, hm2, hm3, hm4, M.invol],
    fun u => by
      by_cases h1 : u = x
      · subst h1; simp [hxz]
      · by_cases h2 : u = z
        · subst h2
          simp only [hne_xz.symm, ↓reduceIte]
          rw [allowedPair_symm]
          exact hxz
        · by_cases h3 : u = y
          · subst h3
            simp only [hne_xy.symm, hzy.symm, ↓reduceIte]
            exact hallow_yw
          · by_cases h4 : u = w
            · subst h4
              simp only [hne_xw.symm, hne_zw.symm, hne_yw.symm, ↓reduceIte]
              rw [allowedPair_symm]
              exact hallow_yw
            · simp [h1, h2, h3, h4, M.allowed u]⟩⟩

/-- **Switch inequality (`p (k_r - D) ≤ 1`):** for every well-formed residual state `st`
and fresh allowed edge `(x, y)`, `hits * (k_r - D) ≤ feasible`. -/
theorem switch_inequality {m : Model} {n : ℕ} (st : ResState m n) (hwf : st.WF)
    (x y : Fin (2 * n)) (hfresh : st.isFresh x y = true) :
    ((resHits st x y).card : ℝ) *
      ((kVal m (st.active.card / 2) : ℝ) - (missingSum st x y : ℝ)) ≤
      (st.feasible.card : ℝ) := by
  have hpart : (resHits st x y).card + (resMisses st x y).card = st.feasible.card :=
    Finset.card_filter_add_card_filter_not (s := st.feasible) (p := fun M => M.1 x = y)
  have hle_feas : (resHits st x y).card ≤ st.feasible.card := by omega
  by_cases hhits : (resHits st x y).Nonempty
  · by_cases hD : kVal m (st.active.card / 2) - 1 ≤ missingSum st x y
    · have hkpos : 1 ≤ kVal m (st.active.card / 2) := kVal_pos m _
      have hD' : (kVal m (st.active.card / 2) : ℝ) - (missingSum st x y : ℝ) ≤ 1 := by
        have hcast : ((kVal m (st.active.card / 2) - 1 : ℕ) : ℝ) ≤ (missingSum st x y : ℝ) := by
          exact_mod_cast hD
        rw [Nat.cast_sub hkpos] at hcast
        push_cast at hcast
        linarith
      have hh0 : (0 : ℝ) ≤ ((resHits st x y).card : ℝ) := Nat.cast_nonneg _
      have hhf : ((resHits st x y).card : ℝ) ≤ (st.feasible.card : ℝ) := by exact_mod_cast hle_feas
      nlinarith
    · have hD : missingSum st x y < kVal m (st.active.card / 2) - 1 := not_le.mp hD
      have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
          mkEdge x y ∉ st.deleted := by
        simpa [ResState.isFresh] using hfresh
      rcases hspec with ⟨hx, hy, hall, _⟩
      let otherMates : Finset (Fin (2 * n)) :=
        (st.active.filter (fun z => allowedPair m x z = true)).erase y
      have hother_card : otherMates.card = kVal m (st.active.card / 2) - 1 := by
        rcases hhits with ⟨M₀, hM₀⟩
        have hM₀c : st.consistent M₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hM₀).1).2
        have hy_in : y ∈ st.active.filter (fun z => allowedPair m x z = true) :=
          Finset.mem_filter.mpr ⟨hy, hall⟩
        dsimp only [otherMates]
        rw [Finset.card_erase_of_mem hy_in, hwf.active_mates_card hM₀c hx]
      let goodMates : Matching m n → Finset (Fin (2 * n)) := fun M =>
        otherMates.filter (fun z => mkEdge x z ∉ st.deleted ∧ mkEdge y (M.1 z) ∉ st.deleted)
      have hgood_card : ∀ M ∈ resHits st x y,
          kVal m (st.active.card / 2) - 1 - missingSum st x y ≤ (goodMates M).card := by
        intro M hM
        have hMxy : M.1 x = y := (Finset.mem_filter.mp hM).2
        let badX := otherMates.filter (fun z => mkEdge x z ∈ st.deleted)
        let badY := otherMates.filter (fun z => mkEdge y (M.1 z) ∈ st.deleted)
        have hbadX_le : badX.card ≤ (delAt st x).card := by
          refine Finset.card_le_card_of_injOn (fun z => mkEdge x z) ?_ ?_
          · intro z hz
            have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz'.2, mkEdge_mem_pair x z⟩)
          · intro z₁ hz₁ z₂ hz₂ heq
            have h1 : x ≠ z₁ := allowedPair_ne (Finset.mem_filter.mp
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1)).2
            rcases mkEdge_eq_iff.mp heq with ⟨_, hzz⟩ | ⟨_, hz1x⟩
            · exact hzz
            · exact absurd hz1x.symm h1
        have hbadY_le : badY.card ≤ (delAt st y).card := by
          refine Finset.card_le_card_of_injOn (fun z => mkEdge y (M.1 z)) ?_ ?_
          · intro z hz
            have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hz'.2, mkEdge_mem_pair y (M.1 z)⟩)
          · intro z₁ hz₁ z₂ hz₂ heq
            have hxz1 : x ≠ z₁ := allowedPair_ne (Finset.mem_filter.mp
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).1)).2
            have hyw1 : y ≠ M.1 z₁ := by
              intro h
              have := congrArg M.1 h
              rw [(M.mate_eq_iff x y).mp hMxy, M.invol] at this
              exact hxz1 this
            rcases mkEdge_eq_iff.mp heq with ⟨_, hm⟩ | ⟨_, hw1y⟩
            · exact M.injective hm
            · exact absurd hw1y.symm hyw1
        have hcov : otherMates ⊆ goodMates M ∪ (badX ∪ badY) := by
          intro z hz
          by_cases h1 : mkEdge x z ∈ st.deleted
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1⟩))
          · by_cases h2 : mkEdge y (M.1 z) ∈ st.deleted
            · exact Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h2⟩))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
        have hle := Finset.card_le_card hcov
        have hu1 := Finset.card_union_le (goodMates M) (badX ∪ badY)
        have hu2 := Finset.card_union_le badX badY
        unfold missingSum
        omega
      let pairs : Finset (Σ _ : Matching m n, Fin (2 * n)) := (resHits st x y).sigma goodMates
      let Φ : (Σ _ : Matching m n, Fin (2 * n)) → Matching m n := fun p =>
        if h : p.1.1 x = y ∧ allowedPair m x p.2 = true ∧ p.2 ≠ y then
          switchMatching p.1 x y p.2 h.1 h.2.1 h.2.2
        else
          p.1
      have hpairs_le : pairs.card ≤ (resMisses st x y).card := by
        refine Finset.card_le_card_of_injOn Φ ?_ ?_
        · intro p hp
          rcases p with ⟨M, z⟩
          rw [Finset.mem_coe, Finset.mem_sigma] at hp
          rcases hp with ⟨hM, hz⟩
          have hMfeas : M ∈ st.feasible := (Finset.mem_filter.mp hM).1
          have hMc : st.consistent M := (Finset.mem_filter.mp hMfeas).2
          have hMxy : M.1 x = y := (Finset.mem_filter.mp hM).2
          have hz_other : z ∈ otherMates := (Finset.mem_filter.mp hz).1
          have hz_ndel : mkEdge x z ∉ st.deleted ∧ mkEdge y (M.1 z) ∉ st.deleted :=
            (Finset.mem_filter.mp hz).2
          have hzy : z ≠ y := (Finset.mem_erase.mp hz_other).1
          have hz_act : z ∈ st.active := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz_other)).1
          have hxz : allowedPair m x z = true :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz_other)).2
          have hw_act : M.1 z ∈ st.active := hwf.mate_mem_active hMc hz_act
          have hcond : M.1 x = y ∧ allowedPair m x z = true ∧ z ≠ y := ⟨hMxy, hxz, hzy⟩
          have hΦ : Φ ⟨M, z⟩ = switchMatching M x y z hMxy hxz hzy := by
            simp [Φ, hcond]
          rw [Finset.mem_coe, hΦ]
          let M' := switchMatching M x y z hMxy hxz hzy
          have hM'x : M'.1 x = z := by simp [M', switchMatching]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · refine ⟨?_, ?_⟩
            · intro q hq
              have hq1 : q.1 ∉ st.active := (hwf.pos_valid q hq).2.1
              have hqx : q.1 ≠ x := fun h => hq1 (h ▸ hx)
              have hqz : q.1 ≠ z := fun h => hq1 (h ▸ hz_act)
              have hqy : q.1 ≠ y := fun h => hq1 (h ▸ hy)
              have hqw : q.1 ≠ M.1 z := fun h => hq1 (h ▸ hw_act)
              have hval : M'.1 q.1 = M.1 q.1 := by
                simp [M', switchMatching, hqx, hqz, hqy, hqw]
              rw [hval]
              exact hMc.1 q hq
            · intro e he hmeq
              have hcanon : e = mkEdge e.1 e.2 := (hwf.del_valid e he).2.2.2
              have hne_xz : x ≠ z := allowedPair_ne hxz
              have hne_xy : x ≠ y := allowedPair_ne hall
              have hne_zw : z ≠ M.1 z := M.ne_mate z
              have hne_xw : x ≠ M.1 z := by
                intro h
                have := congrArg M.1 h
                rw [hMxy, M.invol] at this
                exact hzy this.symm
              have hne_yw : y ≠ M.1 z := by
                intro h
                have := congrArg M.1 h
                rw [(M.mate_eq_iff x y).mp hMxy, M.invol] at this
                exact hne_xz this
              by_cases h1 : e.1 = x
              · have hval : M'.1 e.1 = z := by simp [M', switchMatching, h1]
                rw [hval] at hmeq
                have heq : e = mkEdge x z := by rw [hcanon, h1, ← hmeq]
                exact hz_ndel.1 (heq ▸ he)
              · by_cases h2 : e.1 = z
                · have hval : M'.1 e.1 = x := by simp [M', switchMatching, h2, hne_xz.symm]
                  rw [hval] at hmeq
                  have heq : e = mkEdge x z := by rw [hcanon, h2, ← hmeq, mkEdge_symm]
                  exact hz_ndel.1 (heq ▸ he)
                · by_cases h3 : e.1 = y
                  · have hval : M'.1 e.1 = M.1 z := by
                      simp [M', switchMatching, h3, hne_xy.symm, hzy.symm]
                    rw [hval] at hmeq
                    have heq : e = mkEdge y (M.1 z) := by rw [hcanon, h3, ← hmeq]
                    exact hz_ndel.2 (heq ▸ he)
                  · by_cases h4 : e.1 = M.1 z
                    · have hval : M'.1 e.1 = y := by
                        simp [M', switchMatching, h4, hne_xw.symm, hne_zw.symm, hne_yw.symm]
                      rw [hval] at hmeq
                      have heq : e = mkEdge y (M.1 z) := by
                        rw [hcanon, h4, ← hmeq, mkEdge_symm]
                      exact hz_ndel.2 (heq ▸ he)
                    · have hval : M'.1 e.1 = M.1 e.1 := by
                        simp [M', switchMatching, h1, h2, h3, h4]
                      rw [hval] at hmeq
                      exact hMc.2 e he hmeq
          · rw [hM'x]
            exact hzy
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases p₁ with ⟨M₁, z₁⟩
          rcases p₂ with ⟨M₂, z₂⟩
          rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
          have hxy₁ : M₁.1 x = y := (Finset.mem_filter.mp hp₁.1).2
          have hxy₂ : M₂.1 x = y := (Finset.mem_filter.mp hp₂.1).2
          have ho₁ : z₁ ∈ otherMates := (Finset.mem_filter.mp hp₁.2).1
          have ho₂ : z₂ ∈ otherMates := (Finset.mem_filter.mp hp₂.2).1
          have hzy₁ : z₁ ≠ y := (Finset.mem_erase.mp ho₁).1
          have hzy₂ : z₂ ≠ y := (Finset.mem_erase.mp ho₂).1
          have hxz₁ : allowedPair m x z₁ = true :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase ho₁)).2
          have hxz₂ : allowedPair m x z₂ = true :=
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase ho₂)).2
          have hΦ₁ : Φ ⟨M₁, z₁⟩ = switchMatching M₁ x y z₁ hxy₁ hxz₁ hzy₁ := by
            simp [Φ, hxy₁, hxz₁, hzy₁]
          have hΦ₂ : Φ ⟨M₂, z₂⟩ = switchMatching M₂ x y z₂ hxy₂ hxz₂ hzy₂ := by
            simp [Φ, hxy₂, hxz₂, hzy₂]
          rw [hΦ₁, hΦ₂] at heq
          have hz_eq : z₁ = z₂ := by
            have := congrArg (fun M : Matching m n => M.1 x) heq
            simpa [switchMatching] using this
          subst hz_eq
          have hne_xy : x ≠ y := allowedPair_ne hall
          have hw_eq : M₁.1 z₁ = M₂.1 z₁ := by
            have := congrArg (fun M : Matching m n => M.1 y) heq
            simpa [switchMatching, hne_xy.symm, hzy₁.symm] using this
          have hM_eq : M₁ = M₂ := by
            apply Subtype.ext
            funext u
            by_cases h1 : u = x
            · rw [h1, hxy₁, hxy₂]
            · by_cases h2 : u = z₁
              · rw [h2]; exact hw_eq
              · by_cases h3 : u = y
                · rw [h3, (M₁.mate_eq_iff x y).mp hxy₁, (M₂.mate_eq_iff x y).mp hxy₂]
                · by_cases h4 : u = M₁.1 z₁
                  · rw [h4, M₁.invol, hw_eq, M₂.invol]
                  · have h4' : u ≠ M₂.1 z₁ := by rwa [← hw_eq]
                    have := congrArg (fun M : Matching m n => M.1 u) heq
                    simpa [switchMatching, h1, h2, h3, h4, h4'] using this
          subst hM_eq
          rfl
      have hcard_mul : (resHits st x y).card *
          (kVal m (st.active.card / 2) - 1 - missingSum st x y) ≤ (resMisses st x y).card := by
        calc (resHits st x y).card * (kVal m (st.active.card / 2) - 1 - missingSum st x y)
            = ∑ _M ∈ resHits st x y, (kVal m (st.active.card / 2) - 1 - missingSum st x y) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ M ∈ resHits st x y, (goodMates M).card := Finset.sum_le_sum hgood_card
          _ = pairs.card := (Finset.card_sigma _ _).symm
          _ ≤ (resMisses st x y).card := hpairs_le
      have hcast : ((resHits st x y).card : ℝ) *
          ((kVal m (st.active.card / 2) - 1 - missingSum st x y : ℕ) : ℝ) ≤
          ((resMisses st x y).card : ℝ) := by
        exact_mod_cast hcard_mul
      have hkpos : 1 ≤ kVal m (st.active.card / 2) := kVal_pos m _
      have hsub : ((kVal m (st.active.card / 2) - 1 - missingSum st x y : ℕ) : ℝ) =
          (kVal m (st.active.card / 2) : ℝ) - 1 - (missingSum st x y : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hD), Nat.cast_sub hkpos]
        push_cast
        ring
      have hpartR : ((resHits st x y).card : ℝ) + ((resMisses st x y).card : ℝ) =
          (st.feasible.card : ℝ) := by
        exact_mod_cast hpart
      rw [hsub] at hcast
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hhits
    simp [hhits]

/-! ## 5. Potential, Truncated Drop, and One-Step Drift / MGF Bounds -/

/-- Potential `F = A_r - d / 2` where `r = |active| / 2` and `d = |deleted|`. -/
noncomputable def potential {m : Model} {n : ℕ} (st : ResState m n) : ℝ :=
  AVal m (st.active.card / 2) - (st.deleted.card : ℝ) / 2

/-- Truncated nonnegative potential drop `X = max(0, F_old - F_new)`. -/
noncomputable def stepDrop {m : Model} {n : ℕ} (st : ResState m n)
    (x y : Fin (2 * n)) (ans : Bool) : ℝ :=
  max 0 (potential st - potential (st.step x y ans))

lemma potential_init (m : Model) (n : ℕ) : potential (ResState.init m n) = AVal m n := by
  simp [potential, ResState.init]

lemma potential_empty {m : Model} {n : ℕ} {st : ResState m n} (hwf : st.WF)
    (hact : st.active = ∅) : potential st = 0 := by
  have hdel : st.deleted = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h1 := (hwf.del_valid e he).1
    rw [hact] at h1
    exact Finset.notMem_empty _ h1
  simp [potential, hact, hdel, AVal_zero]

lemma stepDrop_nonneg {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n)) (ans : Bool) :
    0 ≤ stepDrop st x y ans :=
  le_max_left _ _

lemma stepDrop_redundant {m : Model} {n : ℕ} (st : ResState m n) (x y : Fin (2 * n))
    (ans : Bool) (hnot : st.isFresh x y = false) :
    stepDrop st x y ans = 0 := by
  simp [stepDrop, ResState.step, hnot]

lemma potential_diff_miss {m : Model} {n : ℕ} (st : ResState m n)
    (x y : Fin (2 * n)) (hfresh : st.isFresh x y = true) :
    potential st - potential (st.step x y false) = 1 / 2 := by
  have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
      mkEdge x y ∉ st.deleted := by
    simpa [ResState.isFresh] using hfresh
  have hndel : mkEdge x y ∉ st.deleted := hspec.2.2.2
  simp only [potential, ResState.step, hfresh, ↓reduceIte, Bool.false_eq_true,
    Finset.card_insert_of_notMem hndel]
  push_cast
  ring

lemma potential_diff_hit {m : Model} {n : ℕ} (st : ResState m n) (hwf : st.WF)
    (x y : Fin (2 * n)) (hfresh : st.isFresh x y = true) :
    potential st - potential (st.step x y true) =
      ((kVal m (st.active.card / 2) : ℝ) + 1 - (missingSum st x y : ℝ)) / 2 := by
  have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
      mkEdge x y ∉ st.deleted := by
    simpa [ResState.isFresh] using hfresh
  rcases hspec with ⟨hx, hy, hall, hndel⟩
  have hxy : x ≠ y := allowedPair_ne hall
  have hy' : y ∈ st.active.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hcard_act : ((st.active.erase x).erase y).card = st.active.card - 2 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx]
    omega
  rcases hwf.active_even with ⟨r, hr⟩
  have hge2 : 2 ≤ st.active.card := by
    have hpair : ({x, y} : Finset (Fin (2 * n))) ⊆ st.active := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card hpair
    rw [Finset.card_pair hxy] at this
    exact this
  have hrpos : 1 ≤ st.active.card / 2 := by omega
  have hdiv : ((st.active.erase x).erase y).card / 2 = st.active.card / 2 - 1 := by omega
  have hdel_disj : Disjoint (delAt st x) (delAt st y) := by
    rw [Finset.disjoint_left]
    intro e hex hey
    have hdel : e ∈ st.deleted := (Finset.mem_filter.mp hex).1
    have hcanon : e = mkEdge e.1 e.2 := (hwf.del_valid e hdel).2.2.2
    rcases (Finset.mem_filter.mp hex).2 with h1 | h1 <;>
      rcases (Finset.mem_filter.mp hey).2 with h2 | h2
    · exact hxy (h1.symm.trans h2)
    · exact hndel (by rw [← h1, ← h2, ← hcanon]; exact hdel)
    · exact hndel (by rw [mkEdge_symm, ← h2, ← h1, ← hcanon]; exact hdel)
    · exact hxy (h1.symm.trans h2)
  let delRest := st.deleted.filter (fun e => e.1 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ x ∧ e.2 ≠ y)
  have hdel_part : delRest.card + (delAt st x ∪ delAt st y).card = st.deleted.card := by
    have heq : delAt st x ∪ delAt st y =
        st.deleted.filter (fun e => ¬ (e.1 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ x ∧ e.2 ≠ y)) := by
      ext e
      simp only [Finset.mem_union, delAt, Finset.mem_filter]
      constructor
      · rintro (⟨h, h1 | h2⟩ | ⟨h, h1 | h2⟩)
        · exact ⟨h, fun hall => hall.1 h1⟩
        · exact ⟨h, fun hall => hall.2.2.1 h2⟩
        · exact ⟨h, fun hall => hall.2.1 h1⟩
        · exact ⟨h, fun hall => hall.2.2.2 h2⟩
      · rintro ⟨h, hnot⟩
        by_cases h1 : e.1 = x
        · exact Or.inl ⟨h, Or.inl h1⟩
        · by_cases h2 : e.1 = y
          · exact Or.inr ⟨h, Or.inl h2⟩
          · by_cases h3 : e.2 = x
            · exact Or.inl ⟨h, Or.inr h3⟩
            · by_cases h4 : e.2 = y
              · exact Or.inr ⟨h, Or.inr h4⟩
              · exact absurd ⟨h1, h2, h3, h4⟩ hnot
    rw [heq]
    exact Finset.card_filter_add_card_filter_not (s := st.deleted)
      (p := fun e => e.1 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ x ∧ e.2 ≠ y)
  have hdel_card : delRest.card + missingSum st x y = st.deleted.card := by
    unfold missingSum
    rw [← Finset.card_union_of_disjoint hdel_disj]
    exact hdel_part
  have hdelR : (st.deleted.card : ℝ) - (delRest.card : ℝ) = (missingSum st x y : ℝ) := by
    have : (delRest.card : ℝ) + (missingSum st x y : ℝ) = (st.deleted.card : ℝ) := by
      exact_mod_cast hdel_card
    linarith
  simp only [potential, ResState.step, hfresh, ↓reduceIte, hdiv]
  change AVal m (st.active.card / 2) - (st.deleted.card : ℝ) / 2 -
      (AVal m (st.active.card / 2 - 1) - (delRest.card : ℝ) / 2) = _
  linarith [AVal_sub_pred m hrpos, hdelR]

/-- Upper half of the range `[0, n]` of the truncated drop; `stepDrop_nonneg` is the lower half. -/
lemma stepDrop_le_n {m : Model} {n : ℕ} (hn : 1 ≤ n) (st : ResState m n) (hwf : st.WF)
    (x y : Fin (2 * n)) (ans : Bool) : stepDrop st x y ans ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hf : st.isFresh x y = true
  · cases ans with
    | false =>
      rw [stepDrop, potential_diff_miss st x y hf]
      exact max_le (by linarith) (by linarith)
    | true =>
      rw [stepDrop, potential_diff_hit st hwf x y hf]
      have hspec : x ∈ st.active ∧ y ∈ st.active ∧ allowedPair m x y = true ∧
          mkEdge x y ∉ st.deleted := by
        simpa [ResState.isFresh] using hf
      have hge2 : 2 ≤ st.active.card := by
        have hpair : ({x, y} : Finset (Fin (2 * n))) ⊆ st.active := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hspec.1
          · exact hspec.2.1
        have := Finset.card_le_card hpair
        rw [Finset.card_pair (allowedPair_ne hspec.2.2.1)] at this
        exact this
      have hle2n : st.active.card ≤ 2 * n := by
        have := Finset.card_le_univ st.active
        simpa [Fintype.card_fin] using this
      have hr1 : 1 ≤ st.active.card / 2 := by omega
      have hrn : st.active.card / 2 ≤ n := by omega
      have hk : ((kVal m (st.active.card / 2) : ℝ) + 1) / 2 ≤ (n : ℝ) :=
        half_kVal_succ_le_n m hr1 hrn
      have hD0 : (0 : ℝ) ≤ (missingSum st x y : ℝ) := Nat.cast_nonneg _
      exact max_le (by linarith) (by linarith)
  · have hnot : st.isFresh x y = false := Bool.eq_false_iff.mpr hf
    rw [stepDrop_redundant st x y ans hnot]
    linarith

/-- **One-step drift bound (`E[X | ℱ] ≤ 1`):** summed over all feasible matchings in `st`. -/
theorem sum_stepDrop_le_card {m : Model} {n : ℕ} (st : ResState m n) (hwf : st.WF)
    (x y : Fin (2 * n)) :
    ∑ M ∈ st.feasible, stepDrop st x y (edgeAnswer M x y) ≤ (st.feasible.card : ℝ) := by
  by_cases hf : st.isFresh x y = true
  · have hpart : (resHits st x y).card + (resMisses st x y).card = st.feasible.card :=
      Finset.card_filter_add_card_filter_not (s := st.feasible) (p := fun M => M.1 x = y)
    have hsplit : ∑ M ∈ st.feasible, stepDrop st x y (edgeAnswer M x y) =
        (∑ M ∈ resHits st x y, stepDrop st x y (edgeAnswer M x y)) +
        (∑ M ∈ resMisses st x y, stepDrop st x y (edgeAnswer M x y)) := by
      exact (Finset.sum_filter_add_sum_filter_not st.feasible (fun M => M.1 x = y)
        (fun M => stepDrop st x y (edgeAnswer M x y))).symm
    have hsum_hit : ∑ M ∈ resHits st x y, stepDrop st x y (edgeAnswer M x y) =
        ((resHits st x y).card : ℝ) * stepDrop st x y true := by
      calc ∑ M ∈ resHits st x y, stepDrop st x y (edgeAnswer M x y)
          = ∑ _M ∈ resHits st x y, stepDrop st x y true := by
            refine Finset.sum_congr rfl fun M hM => ?_
            have hMxy : M.1 x = y := (Finset.mem_filter.mp hM).2
            simp [edgeAnswer, hMxy]
        _ = ((resHits st x y).card : ℝ) * stepDrop st x y true := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_miss : ∑ M ∈ resMisses st x y, stepDrop st x y (edgeAnswer M x y) =
        ((resMisses st x y).card : ℝ) * (1 / 2) := by
      calc ∑ M ∈ resMisses st x y, stepDrop st x y (edgeAnswer M x y)
          = ∑ _M ∈ resMisses st x y, (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl fun M hM => ?_
            have hMxy : M.1 x ≠ y := (Finset.mem_filter.mp hM).2
            simp [edgeAnswer, hMxy, stepDrop, potential_diff_miss st x y hf]
        _ = ((resMisses st x y).card : ℝ) * (1 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hsum_hit, hsum_miss]
    have hpartR : ((resHits st x y).card : ℝ) + ((resMisses st x y).card : ℝ) =
        (st.feasible.card : ℝ) := by
      exact_mod_cast hpart
    rw [stepDrop, potential_diff_hit st hwf x y hf]
    by_cases hD : (missingSum st x y : ℝ) ≤ (kVal m (st.active.card / 2) : ℝ)
    · have hmax : max 0 (((kVal m (st.active.card / 2) : ℝ) + 1 - (missingSum st x y : ℝ)) / 2) =
          ((kVal m (st.active.card / 2) : ℝ) + 1 - (missingSum st x y : ℝ)) / 2 :=
        max_eq_right (by linarith)
      rw [hmax]
      have hsw := switch_inequality st hwf x y hf
      linarith
    · have hD : (kVal m (st.active.card / 2) : ℝ) < (missingSum st x y : ℝ) := not_le.mp hD
      have hD_nat : kVal m (st.active.card / 2) + 1 ≤ missingSum st x y := by
        have : kVal m (st.active.card / 2) < missingSum st x y := by exact_mod_cast hD
        omega
      have hD1 : (kVal m (st.active.card / 2) : ℝ) + 1 ≤ (missingSum st x y : ℝ) := by
        exact_mod_cast hD_nat
      have hmax : max 0 (((kVal m (st.active.card / 2) : ℝ) + 1 - (missingSum st x y : ℝ)) / 2) = 0 :=
        max_eq_left (by linarith)
      rw [hmax]
      have hm0 : (0 : ℝ) ≤ ((resMisses st x y).card : ℝ) := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ ((resHits st x y).card : ℝ) := Nat.cast_nonneg _
      linarith
  · have hnot : st.isFresh x y = false := Bool.eq_false_iff.mpr hf
    simp only [stepDrop_redundant st x y _ hnot, Finset.sum_const_zero]
    exact Nat.cast_nonneg _

/-- **One-step conditional MGF bound:** for `n ≥ 1`, `l ≥ 0`, well-formed `st`, and any `(x, y)`,
`∑_{M ∈ C} exp(l X(M) / n) ≤ |C| exp((e^l - 1) / n)`. -/
theorem sum_exp_stepDrop_le {m : Model} {n : ℕ} (hn : 1 ≤ n) (st : ResState m n) (hwf : st.WF)
    {l : ℝ} (hl : 0 ≤ l) (x y : Fin (2 * n)) :
    ∑ M ∈ st.feasible, Real.exp (l * stepDrop st x y (edgeAnswer M x y) / (n : ℝ)) ≤
      (st.feasible.card : ℝ) * Real.exp ((Real.exp l - 1) / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_ge : 0 ≤ Real.exp l - 1 := by linarith [Real.one_le_exp hl]
  have hpoint : ∀ M ∈ st.feasible,
      Real.exp (l * stepDrop st x y (edgeAnswer M x y) / (n : ℝ)) ≤
        1 + (Real.exp l - 1) * (stepDrop st x y (edgeAnswer M x y) / (n : ℝ)) := by
    intro M _
    have h0 : 0 ≤ stepDrop st x y (edgeAnswer M x y) / (n : ℝ) :=
      div_nonneg (stepDrop_nonneg _ _ _ _) (le_of_lt hnpos)
    have h1 : stepDrop st x y (edgeAnswer M x y) / (n : ℝ) ≤ 1 :=
      (div_le_one hnpos).mpr (stepDrop_le_n hn st hwf x y _)
    have hrew : l * stepDrop st x y (edgeAnswer M x y) / (n : ℝ) =
        l * (stepDrop st x y (edgeAnswer M x y) / (n : ℝ)) := by ring
    rw [hrew]
    exact exp_chord_bound hl h0 h1
  calc ∑ M ∈ st.feasible, Real.exp (l * stepDrop st x y (edgeAnswer M x y) / (n : ℝ))
      ≤ ∑ M ∈ st.feasible,
          (1 + (Real.exp l - 1) * (stepDrop st x y (edgeAnswer M x y) / (n : ℝ))) :=
        Finset.sum_le_sum hpoint
    _ = (st.feasible.card : ℝ) +
          ((Real.exp l - 1) / (n : ℝ)) *
            ∑ M ∈ st.feasible, stepDrop st x y (edgeAnswer M x y) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        ring
    _ ≤ (st.feasible.card : ℝ) + ((Real.exp l - 1) / (n : ℝ)) * (st.feasible.card : ℝ) := by
        have hcoef : 0 ≤ (Real.exp l - 1) / (n : ℝ) := div_nonneg hexp_ge (le_of_lt hnpos)
        linarith [mul_le_mul_of_nonneg_left (sum_stepDrop_le_card st hwf x y) hcoef]
    _ = (st.feasible.card : ℝ) * (1 + (Real.exp l - 1) / (n : ℝ)) := by ring
    _ ≤ (st.feasible.card : ℝ) * Real.exp ((Real.exp l - 1) / (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        linarith [Real.add_one_le_exp ((Real.exp l - 1) / (n : ℝ))]

end MatchingQueryComplexity
