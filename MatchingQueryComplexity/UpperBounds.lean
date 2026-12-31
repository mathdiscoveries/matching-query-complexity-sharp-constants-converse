/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MatchingQueryComplexity.LowerBounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Upper Bounds: Randomized Greedy Clearing Strategy and Sub-Gaussian Tail

Constructs the single randomized greedy clearing algorithm `greedyStrategy m n`
and proves:
1. It clears and reconstructs every input matching `M` with probability `1`.
2. Its exact expected query cost on every input matching `M` is `A_n`.
3. Its query cost on every input matching `M` satisfies the sub-Gaussian upper tail
   `Pr[cost > A_n + u] ≤ exp(-u^2 / (2 n A_n)) ≤ exp(-u^2 / (2 n (A_n + u)))`
   for `n ≥ 1` and every `u ≥ 0`.

Also constructs `truncatedGreedyStrategy` (from `truncateDet`) and `mixedStrategy` for the
transition-window and expected-cost tradeoff corollaries, and `discreteMeasure` for the laws
of the coins.
-/

@[expose] public section

namespace MatchingQueryComplexity

open scoped BigOperators ENNReal Classical
open MeasureTheory

/-! ## 1. Finite Discrete Probability Measures -/

/-- Sum of point masses `w : α → ℝ≥0∞` on a type `α` with discrete σ-algebra `⊤`. For finite
`α` and weights of sum `1` it is a probability measure (`discreteMeasure_isProbability`). -/
noncomputable def discreteMeasure {α : Type*} (w : α → ENNReal) : @Measure α ⊤ :=
  letI : MeasurableSpace α := ⊤
  Measure.sum (fun a => w a • Measure.dirac a)

lemma discreteMeasure_apply {α : Type*} [Fintype α] (w : α → ENNReal) (s : Set α) :
    discreteMeasure w s = ∑ a : α, if a ∈ s then w a else 0 := by
  letI : MeasurableSpace α := ⊤
  have hs : MeasurableSet s := trivial
  unfold discreteMeasure
  rw [Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' a hs]
  by_cases ha : a ∈ s <;> simp [Set.indicator, ha]

lemma discreteMeasure_isProbability {α : Type*} [Fintype α] (w : α → ENNReal)
    (hw : ∑ a : α, w a = 1) : @IsProbabilityMeasure α ⊤ (discreteMeasure w) := by
  letI : MeasurableSpace α := ⊤
  refine ⟨?_⟩
  rw [discreteMeasure_apply]
  simpa using hw

lemma lintegral_discreteMeasure {α : Type*} [Fintype α] (w f : α → ENNReal) :
    (letI : MeasurableSpace α := ⊤; ∫⁻ a, f a ∂(discreteMeasure w)) =
      ∑ a : α, w a * f a := by
  letI : MeasurableSpace α := ⊤
  have hf : Measurable f := fun _ _ => trivial
  unfold discreteMeasure
  rw [lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' a hf, smul_eq_mul]

/-! ## 2. Uniform Permutation Marginals -/

/-- Averaging `f (σ.symm idx)` uniformly over all permutations `σ : Equiv.Perm (Fin k)`
yields the exact uniform average `(∑ i : Fin k, f i) / k`. -/
lemma sum_perm_symm_apply {k : ℕ} (idx : Fin k) (f : Fin k → ℝ) :
    (∑ σ : Equiv.Perm (Fin k), f (σ.symm idx)) / (Fintype.card (Equiv.Perm (Fin k)) : ℝ) =
      (∑ i : Fin k, f i) / (k : ℝ) := by
  have hkpos : 0 < k := Fin.pos idx
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  let fib : Fin k → Finset (Equiv.Perm (Fin k)) :=
    fun i => Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ.symm idx = i)
  have hfib_eq : ∀ i : Fin k, (fib i).card = (fib idx).card := by
    intro i
    refine Finset.card_bij (fun σ _ => (Equiv.swap i idx).trans σ) ?_ ?_ ?_
    · intro σ hσ
      have h : σ.symm idx = i := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [Equiv.symm_trans, Equiv.trans_apply, h]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext
      intro x
      have hx := congrArg (fun e : Equiv.Perm (Fin k) => e (Equiv.swap i idx x)) h
      simpa [Equiv.trans_apply] using hx
    · intro τ hτ
      have h : τ.symm idx = idx := (Finset.mem_filter.mp hτ).2
      refine ⟨(Equiv.swap i idx).trans τ, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [Equiv.symm_trans, Equiv.trans_apply, h]
      · apply Equiv.ext
        intro x
        simp [Equiv.trans_apply]
  have hcard_total :
      Fintype.card (Equiv.Perm (Fin k)) = k * (fib idx).card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
      (t := (Finset.univ : Finset (Fin k))) (f := fun σ : Equiv.Perm (Fin k) => σ.symm idx)
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at hsum
    rw [hsum]
    calc ∑ i : Fin k, (fib i).card
        = ∑ _i : Fin k, (fib idx).card := Finset.sum_congr rfl fun i _ => hfib_eq i
      _ = k * (fib idx).card := by simp [Finset.sum_const]
  have hc_pos : 0 < (fib idx).card := by
    refine Finset.card_pos.mpr ⟨Equiv.refl _, ?_⟩
    simp [fib]
  have hcR : (0 : ℝ) < ((fib idx).card : ℝ) := by exact_mod_cast hc_pos
  have hsum_f :
      ∑ σ : Equiv.Perm (Fin k), f (σ.symm idx) =
        ((fib idx).card : ℝ) * ∑ i : Fin k, f i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : Equiv.Perm (Fin k) => σ.symm idx) (fun _ _ => Finset.mem_univ _),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ σ ∈ fib i, f (σ.symm idx)
        = ∑ _σ ∈ fib i, f i := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [(Finset.mem_filter.mp hσ).2]
      _ = ((fib i).card : ℝ) * f i := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((fib idx).card : ℝ) * f i := by rw [hfib_eq i]
  rw [hsum_f, hcard_total]
  push_cast
  field_simp [ne_of_gt hkR, ne_of_gt hcR]

lemma sum_fin_succ_eq (k : ℕ) :
    (∑ i : Fin k, ((i.val : ℝ) + 1)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-! ## 3. Deterministic-Pivot Randomized Greedy Algorithm -/

/-- Coin space of the randomized greedy algorithm: one independent uniform permutation
of the `k_r` active potential mates at each stage `s ∈ Fin n` (`r = n - s`). -/
abbrev GreedyCoin (m : Model) (n : ℕ) :=
  (s : Fin n) → Equiv.Perm (Fin (kVal m (n - s.val)))

/-- Reconstruct a vertex's mate from an explicit list of discovered pairs. -/
def lookupMate {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n))) (v : Fin (2 * n)) :
    Fin (2 * n) :=
  match pairs.find? (fun p => decide (p.1 = v ∨ p.2 = v)) with
  | some (a, b) => if a = v then b else a
  | none => v

/-- Assemble a `Matching m n` from discovered pairs when they form a valid involution
over allowed pairs. -/
def buildMatching {m : Model} {n : ℕ} (pairs : List (Fin (2 * n) × Fin (2 * n))) :
    Option (Matching m n) :=
  let f := lookupMate pairs
  if h : (∀ x, f (f x) = x) ∧ ∀ x, allowedPair m x (f x) = true then
    some ⟨f, h⟩
  else
    none

/-- Internal replay state of the deterministic greedy strategy for fixed coins `ω`. -/
structure GreedyState (m : Model) (n : ℕ) where
  active : Finset (Fin (2 * n))
  pairs : List (Fin (2 * n) × Fin (2 * n))
  stage : ℕ
  attempt : ℕ

/-- Next query chosen by `ω` at greedy state `gs`, or `none` if finished / invalid. -/
def greedyQuery {m : Model} {n : ℕ} (ω : GreedyCoin m n) (gs : GreedyState m n) :
    Option (Fin (2 * n) × Fin (2 * n)) :=
  if hs : gs.stage < n then
    if hact : gs.active.Nonempty then
      let x := gs.active.min' hact
      let mates := (gs.active.filter (fun y => allowedPair m x y = true)).sort (· ≤ ·)
      if ha : gs.attempt < kVal m (n - gs.stage) then
        if hml : mates.length = kVal m (n - gs.stage) then
          let idx := ω ⟨gs.stage, hs⟩ ⟨gs.attempt, ha⟩
          some (x, mates[idx.val]'(by rw [hml]; exact idx.isLt))
        else none
      else none
    else none
  else none

/-- Replay answer history `h` through the greedy state machine for coins `ω`. -/
def greedyReplay {m : Model} {n : ℕ} (ω : GreedyCoin m n) :
    List Bool → GreedyState m n → GreedyState m n
  | [], gs => gs
  | b :: bs, gs =>
    match greedyQuery ω gs with
    | none => gs
    | some (x, y) =>
      if b then
        greedyReplay ω bs ⟨(gs.active.erase x).erase y, (x, y) :: gs.pairs, gs.stage + 1, 0⟩
      else
        greedyReplay ω bs ⟨gs.active, gs.pairs, gs.stage, gs.attempt + 1⟩

/-- Deterministic greedy strategy for fixed random ordering coins `ω : GreedyCoin m n`. -/
def greedyDet {m : Model} {n : ℕ} (ω : GreedyCoin m n) : DetStrategy m n := fun h =>
  let gs := greedyReplay ω h ⟨Finset.univ, [], 0, 0⟩
  match greedyQuery ω gs with
  | some (x, y) => .query x y
  | none => .halt (buildMatching gs.pairs)

/-- Uniform probability measure on `GreedyCoin m n`. -/
noncomputable def greedyMeasure (m : Model) (n : ℕ) : @Measure (GreedyCoin m n) ⊤ :=
  discreteMeasure (fun _ : GreedyCoin m n => (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹)

lemma greedyMeasure_isProbability (m : Model) (n : ℕ) :
    @IsProbabilityMeasure (GreedyCoin m n) ⊤ (greedyMeasure m n) := by
  refine discreteMeasure_isProbability _ ?_
  have hne : Nonempty (GreedyCoin m n) := ⟨fun _ => Equiv.refl _⟩
  have hpos : 0 < Fintype.card (GreedyCoin m n) := Fintype.card_pos_iff.mpr hne
  have hne0 : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have htop : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hne0 htop

/-- The randomized greedy clearing strategy packaged as a `RandStrategy m n`. -/
noncomputable def greedyStrategy (m : Model) (n : ℕ) : RandStrategy m n where
  Coin := GreedyCoin m n
  meas := ⊤
  μ := greedyMeasure m n
  prob := greedyMeasure_isProbability m n
  strat := greedyDet
  measurable_action := fun _ _ => trivial

/-! ## 4. Exact Stage-by-Stage Trace on Any Fixed Matching `M` -/

/-- Active vertex set at the beginning of stage `s` on fixed matching `M` (independent of `ω`). -/
def activeOf {m : Model} {n : ℕ} (M : Matching m n) : ℕ → Finset (Fin (2 * n))
  | 0 => Finset.univ
  | s + 1 =>
    let act := activeOf M s
    if h : act.Nonempty then
      let x := act.min' h
      (act.erase x).erase (M.1 x)
    else
      ∅

lemma activeOf_inv {m : Model} {n : ℕ} (M : Matching m n) :
    ∀ s ≤ n, (activeOf M s).card = 2 * (n - s) ∧
      (∀ v ∈ activeOf M s, M.1 v ∈ activeOf M s) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [activeOf]
  | succ s ih =>
    intro hs
    rcases ih (Nat.le_of_succ_le hs) with ⟨hcard, hpres⟩
    have hne : (activeOf M s).Nonempty := Finset.card_pos.mp (by omega)
    set x := (activeOf M s).min' hne
    have hx : x ∈ activeOf M s := Finset.min'_mem _ hne
    have hmx : M.1 x ∈ activeOf M s := hpres x hx
    have hne_x : x ≠ M.1 x := M.ne_mate x
    have hmx' : M.1 x ∈ (activeOf M s).erase x := Finset.mem_erase.mpr ⟨hne_x.symm, hmx⟩
    have heq : activeOf M (s + 1) = ((activeOf M s).erase x).erase (M.1 x) := by
      simp [activeOf, hne, x]
    rw [heq]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_erase_of_mem hmx', Finset.card_erase_of_mem hx]
      omega
    · intro v hv
      have hv1 := Finset.mem_erase.mp hv
      have hv2 := Finset.mem_erase.mp hv1.2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hpres v hv2.2⟩⟩
      · intro h; exact hv2.1 (M.injective h)
      · intro h; exact hv1.1 (by rw [← h, M.invol])

lemma activeOf_nonempty {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) :
    (activeOf M s.val).Nonempty := by
  have hcard := (activeOf_inv M s.val (le_of_lt s.isLt)).1
  exact Finset.card_pos.mp (by omega)

/-- Active potential mates of any `x ∈ act` when `M.1` preserves `act` of cardinality `2r`. -/
lemma active_mates_card_of_inv {m : Model} {n : ℕ} (M : Matching m n)
    {act : Finset (Fin (2 * n))} {r : ℕ} (hr : 1 ≤ r)
    (hcard : act.card = 2 * r) (hpres : ∀ v ∈ act, M.1 v ∈ act)
    {x : Fin (2 * n)} (hx : x ∈ act) :
    (act.filter (fun z => allowedPair m x z = true)).card = kVal m r := by
  cases m with
  | unrestricted =>
    rw [kVal_unrestricted hr]
    have hfilt : act.filter (fun z => allowedPair .unrestricted x z = true) = act.erase x := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, allowedPair, decide_eq_true_eq]
      exact ⟨fun ⟨hz, hne⟩ => ⟨hne.symm, hz⟩, fun ⟨hne, hz⟩ => ⟨hz, hne.symm⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hx]
    omega
  | knownSides =>
    rw [kVal_knownSides hr]
    let L := act.filter (fun z => z.val < n)
    let R := act.filter (fun z => ¬ z.val < n)
    have hsum : L.card + R.card = act.card :=
      Finset.card_filter_add_card_filter_not (s := act) (p := fun z => z.val < n)
    have heq : L.card = R.card := by
      refine Finset.card_bij (fun z _ => M.1 z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨hpres z hz.1, ?_⟩
        have hall := M.allowed z
        simp [allowedPair, hz.2] at hall
        exact Nat.not_lt.mpr hall
      · intro z₁ _ z₂ _ h; exact M.injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨M.1 w, ?_, M.invol w⟩
        rw [Finset.mem_filter]
        refine ⟨hpres w hw.1, ?_⟩
        have hall := M.allowed w
        simp [allowedPair, hw.2] at hall
        exact hall
    have hL : L.card = r := by omega
    have hR : R.card = r := by omega
    by_cases hxn : x.val < n
    · have hfilt : act.filter (fun z => allowedPair .knownSides x z = true) = R := by
        ext z; simp [allowedPair, R, hxn]
      rw [hfilt, hR]
    · have hfilt : act.filter (fun z => allowedPair .knownSides x z = true) = L := by
        ext z; simp [allowedPair, L, hxn]
      rw [hfilt, hL]

/-- Pivot vertex selected deterministically at stage `s : Fin n` on matching `M`. -/
def pivotOf {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) : Fin (2 * n) :=
  (activeOf M s.val).min' (activeOf_nonempty M s)

/-- Sorted list of active potential mates of `pivotOf M s` on matching `M`. -/
def matesOf {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) : List (Fin (2 * n)) :=
  ((activeOf M s.val).filter (fun y => allowedPair m (pivotOf M s) y = true)).sort (· ≤ ·)

lemma matesOf_length {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) :
    (matesOf M s).length = kVal m (n - s.val) := by
  unfold matesOf
  rw [Finset.length_sort]
  rcases activeOf_inv M s.val (le_of_lt s.isLt) with ⟨hcard, hpres⟩
  exact active_mates_card_of_inv M (by omega : 1 ≤ n - s.val) hcard hpres
    (Finset.min'_mem _ (activeOf_nonempty M s))

lemma mate_mem_matesOf {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) :
    M.1 (pivotOf M s) ∈ matesOf M s := by
  unfold matesOf
  rw [Finset.mem_sort, Finset.mem_filter]
  rcases activeOf_inv M s.val (le_of_lt s.isLt) with ⟨_, hpres⟩
  exact ⟨hpres _ (Finset.min'_mem _ (activeOf_nonempty M s)), M.allowed _⟩

/-- Unique index in `Fin (kVal m (n - s))` of the true mate `M(pivotOf M s)` inside `matesOf M s`. -/
def mateIdx {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) : Fin (kVal m (n - s.val)) :=
  ⟨(matesOf M s).idxOf (M.1 (pivotOf M s)), by
    rw [← matesOf_length M s]
    exact List.idxOf_lt_length_iff.mpr (mate_mem_matesOf M s)⟩

lemma matesOf_getElem_mateIdx {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) :
    (matesOf M s)[(mateIdx M s).val]'(by rw [matesOf_length]; exact (mateIdx M s).isLt) =
      M.1 (pivotOf M s) := by
  unfold mateIdx
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mate_mem_matesOf M s))

lemma matesOf_nodup {m : Model} {n : ℕ} (M : Matching m n) (s : Fin n) :
    (matesOf M s).Nodup :=
  Finset.sort_nodup _ _

/-- Zero-indexed hit position `((ω s).symm (mateIdx M s)).val ∈ {0, ..., k_r - 1}` at stage `s`. -/
def hitPos {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) (s : Fin n) : ℕ :=
  ((ω s).symm (mateIdx M s)).val

lemma hitPos_lt {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) (s : Fin n) :
    hitPos M ω s < kVal m (n - s.val) :=
  ((ω s).symm (mateIdx M s)).isLt

/-- Total number of queries made by `greedyDet ω` on `M` across stages `0, ..., s - 1`. -/
def cumQueries {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) (s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range s, if hi : i < n then hitPos M ω ⟨i, hi⟩ + 1 else 0

/-- Answer transcript produced by `greedyDet ω` on `M` across stages `0, ..., s - 1`. -/
def cumHist {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) : ℕ → List Bool
  | 0 => []
  | s + 1 =>
    if hs : s < n then
      cumHist M ω s ++ (List.replicate (hitPos M ω ⟨s, hs⟩) false ++ [true])
    else
      cumHist M ω s

/-- Exact list of matched pairs collected across stages `0, ..., s - 1`. -/
def cumPairs {m : Model} {n : ℕ} (M : Matching m n) : ℕ → List (Fin (2 * n) × Fin (2 * n))
  | 0 => []
  | s + 1 =>
    if hs : s < n then
      (pivotOf M ⟨s, hs⟩, M.1 (pivotOf M ⟨s, hs⟩)) :: cumPairs M s
    else
      cumPairs M s

lemma greedyReplay_append {m : Model} {n : ℕ} (ω : GreedyCoin m n)
    (h₁ h₂ : List Bool) (gs : GreedyState m n) :
    greedyReplay ω (h₁ ++ h₂) gs = greedyReplay ω h₂ (greedyReplay ω h₁ gs) := by
  induction h₁ generalizing gs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, greedyReplay]
    cases hq : greedyQuery ω gs with
    | none =>
      -- Once `greedyQuery ω gs = none`, all further steps leave `gs` unchanged.
      have hfix : ∀ l : List Bool, greedyReplay ω l gs = gs := by
        intro l
        induction l with
        | nil => rfl
        | cons a as _ => simp [greedyReplay, hq]
      rw [hfix]
    | some p =>
      cases b <;> exact ih _

lemma cumPairs_inv {m : Model} {n : ℕ} (M : Matching m n) :
    ∀ s ≤ n,
      (∀ p ∈ cumPairs M s, M.1 p.1 = p.2) ∧
      (∀ v : Fin (2 * n), v ∉ activeOf M s →
        ∃ p ∈ cumPairs M s, p.1 = v ∨ p.2 = v) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [cumPairs, activeOf]
  | succ s ih =>
    intro hs
    rcases ih (Nat.le_of_succ_le hs) with ⟨hmate, hcov⟩
    have hslt : s < n := by omega
    have hne := activeOf_nonempty M ⟨s, hslt⟩
    have hact : activeOf M (s + 1) =
        ((activeOf M s).erase (pivotOf M ⟨s, hslt⟩)).erase (M.1 (pivotOf M ⟨s, hslt⟩)) := by
      simp [activeOf, hne, pivotOf]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [cumPairs, hslt, ↓reduceDIte, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rfl
      · exact hmate p hp
    · intro v hv
      rw [hact] at hv
      by_cases h1 : v = pivotOf M ⟨s, hslt⟩
      · rw [h1]
        refine ⟨(pivotOf M ⟨s, hslt⟩, M.1 (pivotOf M ⟨s, hslt⟩)), ?_, Or.inl rfl⟩
        simp [cumPairs, hslt]
      · by_cases h2 : v = M.1 (pivotOf M ⟨s, hslt⟩)
        · refine ⟨(pivotOf M ⟨s, hslt⟩, M.1 (pivotOf M ⟨s, hslt⟩)), ?_, Or.inr h2.symm⟩
          simp [cumPairs, hslt]
        · have hvold : v ∉ activeOf M s := by
            intro hmem
            exact hv (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hmem⟩⟩)
          rcases hcov v hvold with ⟨p, hp, hpv⟩
          refine ⟨p, ?_, hpv⟩
          simp [cumPairs, hslt, hp]

lemma buildMatching_cumPairs_n {m : Model} {n : ℕ} (M : Matching m n) :
    buildMatching (cumPairs M n) = some M := by
  rcases cumPairs_inv M n le_rfl with ⟨hmate, hcov⟩
  have hact0 : activeOf M n = ∅ := by
    have hcard := (activeOf_inv M n le_rfl).1
    exact Finset.card_eq_zero.mp (by omega)
  have hlookup : lookupMate (cumPairs M n) = M.1 := by
    funext v
    unfold lookupMate
    have hvnot : v ∉ activeOf M n := by rw [hact0]; exact Finset.notMem_empty v
    rcases hcov v hvnot with ⟨p₀, hp₀, hp₀v⟩
    cases hfind : (cumPairs M n).find? (fun p => decide (p.1 = v ∨ p.2 = v)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind p₀ hp₀
      simp [hp₀v] at hfalse
    | some q =>
      have hqmem : q ∈ cumPairs M n := List.mem_of_find?_eq_some hfind
      have hqpred : q.1 = v ∨ q.2 = v := by
        simpa using List.find?_some hfind
      have hqm : M.1 q.1 = q.2 := hmate q hqmem
      by_cases h1 : q.1 = v
      · simp only [h1, ↓reduceIte]
        rw [← h1, hqm]
      · rcases hqpred with h1' | h2
        · exact absurd h1' h1
        · simp only [h1, ↓reduceIte]
          rw [← h2, ← hqm, M.invol]
  unfold buildMatching
  have hM : (∀ x, M.1 (M.1 x) = x) ∧ ∀ x, allowedPair m x (M.1 x) = true := M.2
  rw [hlookup, dif_pos hM]

/-- Final halt of `greedyDet ω` on any fixed matching `M`, and its successful query in each
stage. The full stage-by-stage trace is an induction inside the proof. -/
theorem greedyDet_trace {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) :
    detRun (greedyDet ω) M (cumQueries M ω n) =
      .halted (cumQueries M ω n) (cumHist M ω n) (some M) ∧
    (∀ s : Fin n,
      detQueryAt (greedyDet ω) M (cumQueries M ω s.val + hitPos M ω s) =
        some (pivotOf M s, M.1 (pivotOf M s))) := by
  have hstage : ∀ s ≤ n,
      greedyReplay ω (cumHist M ω s) ⟨Finset.univ, [], 0, 0⟩ =
        ⟨activeOf M s, cumPairs M s, s, 0⟩ ∧
      (s < n → detRun (greedyDet ω) M (cumQueries M ω s) = .running (cumHist M ω s)) ∧
      (s = n → detRun (greedyDet ω) M (cumQueries M ω n) =
        .halted (cumQueries M ω n) (cumHist M ω n) (some M)) ∧
      (∀ (i : ℕ) (hi : i < s) (hin : i < n),
        detQueryAt (greedyDet ω) M (cumQueries M ω i + hitPos M ω ⟨i, hin⟩) =
          some (pivotOf M ⟨i, hin⟩, M.1 (pivotOf M ⟨i, hin⟩))) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨rfl, fun h0 => ?_, fun h0 => ?_, fun i hi => by omega⟩
      · have hne := activeOf_nonempty M ⟨0, h0⟩
        have hlen := matesOf_length M ⟨0, h0⟩
        have hkpos : 0 < kVal m (n - 0) := kVal_pos m _
        set idx0 := ω ⟨0, h0⟩ ⟨0, hkpos⟩
        have hq0 : greedyQuery ω ⟨Finset.univ, [], 0, 0⟩ =
            some (pivotOf M ⟨0, h0⟩, (matesOf M ⟨0, h0⟩)[idx0.val]'(by rw [hlen]; exact idx0.isLt)) := by
          unfold greedyQuery
          simp only [h0, ↓reduceDIte]
          have hact0 : (Finset.univ : Finset (Fin (2 * n))).Nonempty := by
            simpa [activeOf] using hne
          simp only [hact0, ↓reduceDIte, hkpos]
          have hml0 : (((Finset.univ : Finset (Fin (2 * n))).filter
              (fun y => allowedPair m (Finset.univ.min' hact0) y = true)).sort (· ≤ ·)).length =
              kVal m (n - 0) := hlen
          simp only [hml0, ↓reduceDIte]
          rfl
        simp [cumQueries, cumHist, detRun, greedyDet, greedyReplay, hq0]
      · subst h0
        have hq0 : greedyQuery ω ⟨∅, [], 0, 0⟩ = none := by
          simp [greedyQuery]
        have hbm : buildMatching ([] : List (Fin (2 * 0) × Fin (2 * 0))) = some M :=
          buildMatching_cumPairs_n M
        simp [cumQueries, cumHist, detRun, greedyDet, greedyReplay, hq0, hbm]
    | succ s ih =>
      intro hs
      rcases ih (Nat.le_of_succ_le hs) with ⟨hrep_s, hrun_s_fn, _, hq_prev⟩
      have hslt : s < n := by omega
      have hrun_s : detRun (greedyDet ω) M (cumQueries M ω s) = .running (cumHist M ω s) :=
        hrun_s_fn hslt
      let sf : Fin n := ⟨s, hslt⟩
      set pos := hitPos M ω sf
      have hpos_lt : pos < kVal m (n - s) := hitPos_lt M ω sf
      have hne_s : (activeOf M s).Nonempty := activeOf_nonempty M sf
      have hlen_s : (matesOf M sf).length = kVal m (n - s) := matesOf_length M sf
      -- Inner induction on attempts `j ≤ pos` within stage `s`.
      have hinner : ∀ j ≤ pos,
          greedyReplay ω (cumHist M ω s ++ List.replicate j false) ⟨Finset.univ, [], 0, 0⟩ =
            ⟨activeOf M s, cumPairs M s, s, j⟩ ∧
          detRun (greedyDet ω) M (cumQueries M ω s + j) =
            .running (cumHist M ω s ++ List.replicate j false) := by
        intro j
        induction j with
        | zero =>
          intro _
          simpa using ⟨hrep_s, hrun_s⟩
        | succ j ihj =>
          intro hj
          rcases ihj (Nat.le_of_succ_le hj) with ⟨hrep_j, hrun_j⟩
          have hj_lt : j < kVal m (n - s) := by omega
          set idxj := ω sf ⟨j, hj_lt⟩
          have hqj : greedyQuery ω ⟨activeOf M s, cumPairs M s, s, j⟩ =
              some (pivotOf M sf, (matesOf M sf)[idxj.val]'(by rw [hlen_s]; exact idxj.isLt)) := by
            unfold greedyQuery
            simp only [hslt, ↓reduceDIte, hne_s, hj_lt]
            have hml : (((activeOf M s).filter
                (fun y => allowedPair m ((activeOf M s).min' hne_s) y = true)).sort (· ≤ ·)).length =
                kVal m (n - s) := hlen_s
            simp only [hml, ↓reduceDIte]
            rfl
          have hneq_idx : idxj ≠ mateIdx M sf := by
            intro heq
            have : (⟨j, hj_lt⟩ : Fin (kVal m (n - s))) = (ω sf).symm (mateIdx M sf) := by
              rw [← heq, Equiv.symm_apply_apply]
            have hval : j = pos := congrArg Fin.val this
            omega
          have hneq_mate : (matesOf M sf)[idxj.val]'(by rw [hlen_s]; exact idxj.isLt) ≠ M.1 (pivotOf M sf) := by
            intro heq
            have heq2 : (matesOf M sf)[idxj.val]'(by rw [hlen_s]; exact idxj.isLt) =
                (matesOf M sf)[(mateIdx M sf).val]'(by rw [hlen_s]; exact (mateIdx M sf).isLt) := by
              rw [heq, matesOf_getElem_mateIdx]
            have hidx_eq : idxj.val = (mateIdx M sf).val :=
              (List.Nodup.getElem_inj_iff (matesOf_nodup M sf)).mp heq2
            exact hneq_idx (Fin.ext hidx_eq)
          have hans_f : edgeAnswer M (pivotOf M sf)
              ((matesOf M sf)[idxj.val]'(by rw [hlen_s]; exact idxj.isLt)) = false := by
            simp [edgeAnswer, hneq_mate.symm]
          have hrep_j1 :
              greedyReplay ω (cumHist M ω s ++ List.replicate (j + 1) false)
                ⟨Finset.univ, [], 0, 0⟩ = ⟨activeOf M s, cumPairs M s, s, j + 1⟩ := by
            rw [List.replicate_succ', ← List.append_assoc, greedyReplay_append, hrep_j]
            simp [greedyReplay, hqj]
          have hj1_lt : j + 1 < kVal m (n - s) := by omega
          set idxj1 := ω sf ⟨j + 1, hj1_lt⟩
          have hqj1 : greedyQuery ω ⟨activeOf M s, cumPairs M s, s, j + 1⟩ =
              some (pivotOf M sf, (matesOf M sf)[idxj1.val]'(by rw [hlen_s]; exact idxj1.isLt)) := by
            unfold greedyQuery
            simp only [hslt, ↓reduceDIte, hne_s, hj1_lt]
            have hml : (((activeOf M s).filter
                (fun y => allowedPair m ((activeOf M s).min' hne_s) y = true)).sort (· ≤ ·)).length =
                kVal m (n - s) := hlen_s
            simp only [hml, ↓reduceDIte]
            rfl
          have hdet_j : greedyDet ω (cumHist M ω s ++ List.replicate j false) =
              .query (pivotOf M sf) ((matesOf M sf)[idxj.val]'(by rw [hlen_s]; exact idxj.isLt)) := by
            simp [greedyDet, hrep_j, hqj]
          have hdet_j1 : greedyDet ω (cumHist M ω s ++ List.replicate (j + 1) false) =
              .query (pivotOf M sf) ((matesOf M sf)[idxj1.val]'(by rw [hlen_s]; exact idxj1.isLt)) := by
            simp [greedyDet, hrep_j1, hqj1]
          refine ⟨hrep_j1, ?_⟩
          have hrep_step : (cumHist M ω s ++ List.replicate j false) ++ [false] =
              cumHist M ω s ++ List.replicate (j + 1) false := by
            rw [List.append_assoc, ← List.replicate_succ']
          rw [show cumQueries M ω s + (j + 1) = (cumQueries M ω s + j) + 1 by omega]
          simp only [detRun, hrun_j, hdet_j, hans_f, hrep_step, hdet_j1]
      rcases hinner pos le_rfl with ⟨hrep_pos, hrun_pos⟩
      have hidx_hit : ω sf ⟨pos, hpos_lt⟩ = mateIdx M sf := by
        have : (⟨pos, hpos_lt⟩ : Fin (kVal m (n - s))) = (ω sf).symm (mateIdx M sf) :=
          Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      have hq_pos : greedyQuery ω ⟨activeOf M s, cumPairs M s, s, pos⟩ =
          some (pivotOf M sf, M.1 (pivotOf M sf)) := by
        unfold greedyQuery
        simp only [hslt, ↓reduceDIte, hne_s, hpos_lt]
        have hml : (((activeOf M s).filter
            (fun y => allowedPair m ((activeOf M s).min' hne_s) y = true)).sort (· ≤ ·)).length =
            kVal m (n - s) := hlen_s
        simp only [hml, ↓reduceDIte]
        have hval : (matesOf M sf)[(ω sf ⟨pos, hpos_lt⟩).val]'(by rw [hlen_s]; exact (ω sf _).isLt) =
            M.1 (pivotOf M sf) := by
          simp only [hidx_hit]
          exact matesOf_getElem_mateIdx M sf
        exact congrArg (fun y => some (pivotOf M sf, y)) hval
      have hdet_pos : greedyDet ω (cumHist M ω s ++ List.replicate pos false) =
          .query (pivotOf M sf) (M.1 (pivotOf M sf)) := by
        simp [greedyDet, hrep_pos, hq_pos]
      have hans_t : edgeAnswer M (pivotOf M sf) (M.1 (pivotOf M sf)) = true := by
        simp [edgeAnswer]
      have hcumQ_succ : cumQueries M ω (s + 1) = (cumQueries M ω s + pos) + 1 := by
        unfold cumQueries
        rw [Finset.sum_range_succ]
        simp only [hslt, ↓reduceDIte]
        change cumQueries M ω s + (pos + 1) = (cumQueries M ω s + pos) + 1
        omega
      have hcumH_succ : cumHist M ω (s + 1) =
          (cumHist M ω s ++ List.replicate pos false) ++ [true] := by
        simp [cumHist, hslt, List.append_assoc, pos, sf]
      have hrep_succ : greedyReplay ω (cumHist M ω (s + 1)) ⟨Finset.univ, [], 0, 0⟩ =
          ⟨activeOf M (s + 1), cumPairs M (s + 1), s + 1, 0⟩ := by
        rw [hcumH_succ, greedyReplay_append, hrep_pos]
        simp only [greedyReplay, hq_pos, ↓reduceIte]
        have hact_s1 : activeOf M (s + 1) =
            ((activeOf M s).erase (pivotOf M sf)).erase (M.1 (pivotOf M sf)) := by
          simp [activeOf, hne_s, pivotOf, sf]
        simp [hact_s1, cumPairs, hslt, sf]
      have hq_hit : detQueryAt (greedyDet ω) M (cumQueries M ω s + pos) =
          some (pivotOf M sf, M.1 (pivotOf M sf)) := by
        simp [detQueryAt, hrun_pos, hdet_pos]
      refine ⟨hrep_succ, fun hs1 => ?_, fun hsn => ?_, fun i hi hin => ?_⟩
      · have hne1 := activeOf_nonempty M ⟨s + 1, hs1⟩
        have hlen1 := matesOf_length M ⟨s + 1, hs1⟩
        have hk1 : 0 < kVal m (n - (s + 1)) := kVal_pos m _
        set idx1 := ω ⟨s + 1, hs1⟩ ⟨0, hk1⟩
        have hq1 : greedyQuery ω ⟨activeOf M (s + 1), cumPairs M (s + 1), s + 1, 0⟩ =
            some (pivotOf M ⟨s + 1, hs1⟩, (matesOf M ⟨s + 1, hs1⟩)[idx1.val]'(by rw [hlen1]; exact idx1.isLt)) := by
          unfold greedyQuery
          simp only [hs1, ↓reduceDIte, hne1, hk1]
          have hml1 : (((activeOf M (s + 1)).filter
              (fun y => allowedPair m ((activeOf M (s + 1)).min' hne1) y = true)).sort (· ≤ ·)).length =
              kVal m (n - (s + 1)) := hlen1
          simp only [hml1, ↓reduceDIte]
          rfl
        have hdet1 : greedyDet ω (cumHist M ω (s + 1)) =
            .query (pivotOf M ⟨s + 1, hs1⟩) ((matesOf M ⟨s + 1, hs1⟩)[idx1.val]'(by rw [hlen1]; exact idx1.isLt)) := by
          simp [greedyDet, hrep_succ, hq1]
        rw [hcumQ_succ]
        simp only [detRun, hrun_pos, hdet_pos, hans_t, ← hcumH_succ, hdet1]
      · have hq_end : greedyQuery ω ⟨activeOf M n, cumPairs M n, n, 0⟩ = none := by
          simp [greedyQuery]
        have hdet_end : greedyDet ω (cumHist M ω n) = .halt (some M) := by
          have hrep_n : greedyReplay ω (cumHist M ω n) ⟨Finset.univ, [], 0, 0⟩ =
              ⟨activeOf M n, cumPairs M n, n, 0⟩ := by
            simpa [hsn] using hrep_succ
          simp [greedyDet, hrep_n, hq_end, buildMatching_cumPairs_n M]
        have hcumQ_n : cumQueries M ω n = (cumQueries M ω s + pos) + 1 :=
          (congrArg (cumQueries M ω) hsn.symm).trans hcumQ_succ
        have hcumH_n : cumHist M ω n = (cumHist M ω s ++ List.replicate pos false) ++ [true] :=
          (congrArg (cumHist M ω) hsn.symm).trans hcumH_succ
        rw [hcumQ_n]
        simp only [detRun, hrun_pos, hdet_pos, hans_t, ← hcumH_n, hdet_end]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hq_prev i hlt hin
        · exact hq_hit
  rcases hstage n le_rfl with ⟨_, _, hhalt, hq⟩
  exact ⟨hhalt rfl, fun s => hq s.val s.isLt s.isLt⟩

lemma greedyDet_cost_eq {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) :
    detCost (greedyDet ω) M = (cumQueries M ω n : ENNReal) :=
  detCost_eq_of_halted (greedyDet ω) M (greedyDet_trace M ω).1

lemma greedyDet_reconstructs {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) :
    detReconstructs (greedyDet ω) M :=
  ⟨cumQueries M ω n, cumQueries M ω n, cumHist M ω n, (greedyDet_trace M ω).1⟩

lemma greedyDet_cleared {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) :
    detCleared (greedyDet ω) M := by
  intro x
  have hact0 : x ∉ activeOf M n := by
    have hcard := (activeOf_inv M n le_rfl).1
    have hemp : activeOf M n = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp]
    exact Finset.notMem_empty x
  have hex : ∃ s : Fin n, x ∈ activeOf M s.val ∧ x ∉ activeOf M (s.val + 1) := by
    suffices h : ∀ k ≤ n, x ∉ activeOf M k →
        ∃ s : Fin n, x ∈ activeOf M s.val ∧ x ∉ activeOf M (s.val + 1) by
      exact h n le_rfl hact0
    intro k
    induction k with
    | zero =>
      intro _ hx0
      exact absurd (Finset.mem_univ x) hx0
    | succ k ih =>
      intro hk hxk1
      by_cases hxk : x ∈ activeOf M k
      · exact ⟨⟨k, by omega⟩, hxk, hxk1⟩
      · exact ih (Nat.le_of_succ_le hk) hxk
  rcases hex with ⟨s, hxs, hxs1⟩
  have hne := activeOf_nonempty M s
  have hact_s1 : activeOf M (s.val + 1) =
      ((activeOf M s.val).erase (pivotOf M s)).erase (M.1 (pivotOf M s)) := by
    simp [activeOf, hne, pivotOf]
  rw [hact_s1] at hxs1
  have hq := (greedyDet_trace M ω).2 s
  refine ⟨cumQueries M ω s.val + hitPos M ω s, (pivotOf M s, M.1 (pivotOf M s)), hq, ?_⟩
  by_cases h1 : x = pivotOf M s
  · left
    exact ⟨h1.symm, by rw [h1]⟩
  · by_cases h2 : x = M.1 (pivotOf M s)
    · right
      exact ⟨by rw [h2, M.invol], h2.symm⟩
    · exfalso
      exact hxs1 (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hxs⟩⟩)

/-! ## 5. Exact Mean `A_n` and Sub-Gaussian Upper Tail for `greedyStrategy` -/

lemma cumQueries_eq_sum_fin {m : Model} {n : ℕ} (M : Matching m n) (ω : GreedyCoin m n) :
    (cumQueries M ω n : ℝ) = ∑ s : Fin n, ((hitPos M ω s : ℝ) + 1) := by
  unfold cumQueries
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
    ((if hi : i < n then hitPos M ω ⟨i, hi⟩ + 1 else 0 : ℕ) : ℝ)) n]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [s.isLt]

lemma sum_stage_means_eq_AVal (m : Model) (n : ℕ) :
    ∑ s : Fin n, ((kVal m (n - s.val) : ℝ) + 1) / 2 = AVal m n := by
  rw [AVal_eq_sum]
  refine Finset.sum_bij (fun (s : Fin n) _ => n - s.val) ?_ ?_ ?_ ?_
  · intro s _
    rw [Finset.mem_Icc]
    omega
  · intro s₁ _ s₂ _ h
    ext
    omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨⟨n - r, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

/-- Expectation of a single coordinate function over the product space `GreedyCoin m n`. -/
lemma greedy_coord_avg {m : Model} {n : ℕ} (s : Fin n)
    (g : Equiv.Perm (Fin (kVal m (n - s.val))) → ℝ) :
    (∑ ω : GreedyCoin m n, g (ω s)) / (Fintype.card (GreedyCoin m n) : ℝ) =
      (∑ σ : Equiv.Perm (Fin (kVal m (n - s.val))), g σ) /
        (Fintype.card (Equiv.Perm (Fin (kVal m (n - s.val)))) : ℝ) := by
  let h : (t : Fin n) → Equiv.Perm (Fin (kVal m (n - t.val))) → ℝ :=
    fun t σ => if ht : t = s then g (ht ▸ σ) else 1
  have hsum : ∑ ω : GreedyCoin m n, g (ω s) =
      ∏ t : Fin n, ∑ σ : Equiv.Perm (Fin (kVal m (n - t.val))), h t σ := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_eq_single s]
    · simp [h]
    · intro t _ hne
      simp [h, hne]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hcard : (Fintype.card (GreedyCoin m n) : ℝ) =
      ∏ t : Fin n, (Fintype.card (Equiv.Perm (Fin (kVal m (n - t.val)))) : ℝ) := by
    rw [Fintype.card_pi]
    push_cast
    rfl
  rw [hsum, hcard, ← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp [h]
  · intro t _ hne
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin (kVal m (n - t.val)))) :=
      Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    have hR : (Fintype.card (Equiv.Perm (Fin (kVal m (n - t.val)))) : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hpos
    simp [h, hne, hR]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

lemma greedy_avg_cost_eq_AVal {m : Model} {n : ℕ} (M : Matching m n) :
    (∑ ω : GreedyCoin m n, (cumQueries M ω n : ℝ)) / (Fintype.card (GreedyCoin m n) : ℝ) =
      AVal m n := by
  have hsum : ∑ ω : GreedyCoin m n, (cumQueries M ω n : ℝ) =
      ∑ s : Fin n, ∑ ω : GreedyCoin m n, ((hitPos M ω s : ℝ) + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => cumQueries_eq_sum_fin M ω
  rw [hsum, Finset.sum_div, ← sum_stage_means_eq_AVal m n]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [hitPos]
  rw [greedy_coord_avg s (fun σ => ((σ.symm (mateIdx M s)).val : ℝ) + 1),
    sum_perm_symm_apply (mateIdx M s) (fun i => (i.val : ℝ) + 1),
    sum_fin_succ_eq]
  have hkpos : (0 : ℝ) < (kVal m (n - s.val) : ℝ) := by exact_mod_cast kVal_pos m _
  field_simp [ne_of_gt hkpos]

lemma greedy_mgf_bound {m : Model} {n : ℕ} (hn : 1 ≤ n) (M : Matching m n)
    {l : ℝ} (hl : 0 ≤ l) :
    (∑ ω : GreedyCoin m n, Real.exp (l * ((cumQueries M ω n : ℝ) - AVal m n))) /
        (Fintype.card (GreedyCoin m n) : ℝ) ≤
      Real.exp (l ^ 2 * (n : ℝ) * AVal m n / 2) := by
  let f : (s : Fin n) → Equiv.Perm (Fin (kVal m (n - s.val))) → ℝ := fun s σ =>
    Real.exp (l * (((σ.symm (mateIdx M s)).val : ℝ) + 1 - ((kVal m (n - s.val) : ℝ) + 1) / 2))
  have hprod_sum :
      ∑ ω : GreedyCoin m n, Real.exp (l * ((cumQueries M ω n : ℝ) - AVal m n)) =
        ∏ s : Fin n, ∑ σ : Equiv.Perm (Fin (kVal m (n - s.val))), f s σ := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [cumQueries_eq_sum_fin M ω, ← sum_stage_means_eq_AVal m n, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Real.exp_sum]
    rfl
  have hcard_prod :
      (Fintype.card (GreedyCoin m n) : ℝ) =
        ∏ s : Fin n, (Fintype.card (Equiv.Perm (Fin (kVal m (n - s.val)))) : ℝ) := by
    rw [Fintype.card_pi]
    push_cast
    rfl
  rw [hprod_sum, hcard_prod, ← Finset.prod_div_distrib]
  have hfac : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      (∑ σ : Equiv.Perm (Fin (kVal m (n - s.val))), f s σ) /
          (Fintype.card (Equiv.Perm (Fin (kVal m (n - s.val)))) : ℝ) ≤
        Real.exp (l ^ 2 * ((kVal m (n - s.val) : ℝ) - 1) ^ 2 / 8) := by
    intro s _
    rw [sum_perm_symm_apply (mateIdx M s) (fun i =>
      Real.exp (l * ((i.val : ℝ) + 1 - ((kVal m (n - s.val) : ℝ) + 1) / 2)))]
    have hsum_range :
        ∑ i : Fin (kVal m (n - s.val)),
          Real.exp (l * ((i.val : ℝ) + 1 - ((kVal m (n - s.val) : ℝ) + 1) / 2)) =
        ∑ i ∈ Finset.range (kVal m (n - s.val)),
          Real.exp (l * (((i : ℝ) + 1) - ((kVal m (n - s.val) : ℝ) + 1) / 2)) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        Real.exp (l * (((i : ℝ) + 1) - ((kVal m (n - s.val) : ℝ) + 1) / 2))) (kVal m (n - s.val))
    rw [hsum_range]
    exact uniform_mgf_bound (kVal_pos m _) hl
  have hfac_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (∑ σ : Equiv.Perm (Fin (kVal m (n - s.val))), f s σ) /
            (Fintype.card (Equiv.Perm (Fin (kVal m (n - s.val)))) : ℝ) := by
    intro s _
    exact div_nonneg (Finset.sum_nonneg fun σ _ => le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg _)
  calc ∏ s : Fin n,
          (∑ σ : Equiv.Perm (Fin (kVal m (n - s.val))), f s σ) /
            (Fintype.card (Equiv.Perm (Fin (kVal m (n - s.val)))) : ℝ)
      ≤ ∏ s : Fin n, Real.exp (l ^ 2 * ((kVal m (n - s.val) : ℝ) - 1) ^ 2 / 8) :=
        Finset.prod_le_prod₀ hfac_nonneg hfac
    _ = Real.exp (∑ s : Fin n, l ^ 2 * ((kVal m (n - s.val) : ℝ) - 1) ^ 2 / 8) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (l ^ 2 * (n : ℝ) * AVal m n / 2) := by
        apply Real.exp_le_exp.mpr
        rw [← sum_stage_means_eq_AVal m n, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun s _ => ?_
        have hkr := kr_sq_bound m (r := n - s.val) (n := n) (by omega) (by omega)
        have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
        nlinarith

lemma greedyStrategy_clearProbOn (m : Model) (n : ℕ) (M : Matching m n) :
    clearProbOn (greedyStrategy m n) M = 1 := by
  unfold clearProbOn greedyStrategy
  have huniv : {ω : GreedyCoin m n | detCleared (greedyDet ω) M} = Set.univ := by
    ext ω
    simp [greedyDet_cleared M ω]
  rw [huniv]
  letI : MeasurableSpace (GreedyCoin m n) := ⊤
  letI := greedyMeasure_isProbability m n
  simp [measure_univ]

lemma greedyStrategy_reconstructProbOn (m : Model) (n : ℕ) (M : Matching m n) :
    reconstructProbOn (greedyStrategy m n) M = 1 := by
  unfold reconstructProbOn greedyStrategy
  have huniv : {ω : GreedyCoin m n | detReconstructs (greedyDet ω) M} = Set.univ := by
    ext ω
    simp [greedyDet_reconstructs M ω]
  rw [huniv]
  letI : MeasurableSpace (GreedyCoin m n) := ⊤
  letI := greedyMeasure_isProbability m n
  simp [measure_univ]

lemma greedyStrategy_expectedCostOn (m : Model) (n : ℕ) (M : Matching m n) :
    expectedCostOn (greedyStrategy m n) M = ENNReal.ofReal (AVal m n) := by
  unfold expectedCostOn greedyStrategy greedyMeasure
  rw [lintegral_discreteMeasure]
  have hcard_pos : 0 < Fintype.card (GreedyCoin m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  have hcardR : (0 : ℝ) < (Fintype.card (GreedyCoin m n) : ℝ) := by exact_mod_cast hcard_pos
  rw [← greedy_avg_cost_eq_AVal M, ENNReal.ofReal_div_of_pos hcardR,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [greedyDet_cost_eq M ω, ENNReal.ofReal_natCast]

lemma greedyStrategy_exceedProbOn (m : Model) (n : ℕ) (hn : 1 ≤ n)
    (M : Matching m n) {u : ℝ} (hu : 0 ≤ u) :
    exceedProbOn (greedyStrategy m n) M (AVal m n + u) ≤
      Real.exp (- u ^ 2 / (2 * (n : ℝ) * AVal m n)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hApos : 0 < AVal m n := AVal_pos m hn
  have hcard_pos : 0 < Fintype.card (GreedyCoin m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  have hcardR : (0 : ℝ) < (Fintype.card (GreedyCoin m n) : ℝ) := by exact_mod_cast hcard_pos
  let l : ℝ := u / ((n : ℝ) * AVal m n)
  have hl : 0 ≤ l := div_nonneg hu (mul_nonneg (le_of_lt hnpos) (le_of_lt hApos))
  -- Evaluate `exceedProbOn` directly via `discreteMeasure_apply`.
  have hex_eq :
      exceedProbOn (greedyStrategy m n) M (AVal m n + u) =
        (∑ ω : GreedyCoin m n,
          if AVal m n + u < (cumQueries M ω n : ℝ) then (1 : ℝ) else 0) /
          (Fintype.card (GreedyCoin m n) : ℝ) := by
    unfold exceedProbOn
    change ((greedyMeasure m n) {ω' : GreedyCoin m n |
      ENNReal.ofReal (AVal m n + u) < detCost (greedyDet ω') M}).toReal = _
    unfold greedyMeasure
    rw [discreteMeasure_apply]
    trans (ENNReal.ofReal
      ((∑ ω : GreedyCoin m n,
          if AVal m n + u < (cumQueries M ω n : ℝ) then (1 : ℝ) else 0) /
        (Fintype.card (GreedyCoin m n) : ℝ))).toReal
    · congr 1
      rw [ENNReal.ofReal_div_of_pos hcardR,
        ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split_ifs <;> norm_num),
        ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [Set.mem_ofPred_eq, greedyDet_cost_eq M ω]
      by_cases hlt : AVal m n + u < (cumQueries M ω n : ℝ)
      · have henn : ENNReal.ofReal (AVal m n + u) < (cumQueries M ω n : ENNReal) := by
          rw [← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by linarith) hlt)).mpr hlt
        simp [hlt, henn]
      · have henn : ¬ ENNReal.ofReal (AVal m n + u) < (cumQueries M ω n : ENNReal) := by
          rw [not_lt, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (not_lt.mp hlt)
        simp [hlt, henn]
    · exact ENNReal.toReal_ofReal (div_nonneg
        (Finset.sum_nonneg fun ω _ => by split_ifs <;> norm_num) (le_of_lt hcardR))
  rw [hex_eq]
  have hmarkov :
      ((∑ ω : GreedyCoin m n,
          if AVal m n + u < (cumQueries M ω n : ℝ) then (1 : ℝ) else 0) /
          (Fintype.card (GreedyCoin m n) : ℝ)) * Real.exp (l * u) ≤
        (∑ ω : GreedyCoin m n, Real.exp (l * ((cumQueries M ω n : ℝ) - AVal m n))) /
          (Fintype.card (GreedyCoin m n) : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hcardR)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hlt : AVal m n + u < (cumQueries M ω n : ℝ)
    · simp only [hlt, ↓reduceIte, one_mul]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith) hl
    · simp only [hlt, ↓reduceIte, zero_mul]
      exact le_of_lt (Real.exp_pos _)
  have hcomb := le_trans hmarkov (greedy_mgf_bound hn M hl)
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (l * u))
  calc ((∑ ω : GreedyCoin m n,
          if AVal m n + u < (cumQueries M ω n : ℝ) then (1 : ℝ) else 0) /
          (Fintype.card (GreedyCoin m n) : ℝ)) * Real.exp (l * u)
      ≤ Real.exp (l ^ 2 * (n : ℝ) * AVal m n / 2) := hcomb
    _ = Real.exp (- u ^ 2 / (2 * (n : ℝ) * AVal m n)) * Real.exp (l * u) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [l]
        field_simp [ne_of_gt hnpos, ne_of_gt hApos] <;> ring

/-- **Matching randomized upper bound (`Challenge.lean` theorem 5).** -/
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
  refine ⟨greedyStrategy m n,
    greedyStrategy_clearProbOn m n,
    greedyStrategy_reconstructProbOn m n,
    greedyStrategy_expectedCostOn m n,
    fun M u hu => ?_⟩
  have h1 := greedyStrategy_exceedProbOn m n hn M hu
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact ⟨h1, le_trans h1 (upper_tail_exp_mono hnpos (AVal_pos m hn) hu)⟩

/-! ## 6. Truncated and Mixed Strategies (for Corollaries) -/

/-- Truncate deterministic strategy `S` to make at most `t` queries (preserving any
halt at length `≤ t`, and halting with `none` if `S` tries to query at length `≥ t`). -/
def truncateDet {m : Model} {n : ℕ} (S : DetStrategy m n) (t : ℕ) : DetStrategy m n :=
  fun h =>
    match S h with
    | .halt out => .halt out
    | .query x y => if h.length < t then .query x y else .halt none

lemma truncateDet_cost_le {m : Model} {n : ℕ} (S : DetStrategy m n) (t : ℕ) (M : Matching m n) :
    detCost (truncateDet S t) M ≤ (t : ENNReal) := by
  cases hr : detRun (truncateDet S t) M t with
  | halted s h out =>
    rw [detCost_eq_of_halted (truncateDet S t) M hr]
    exact_mod_cast (detRun_halted_inv (truncateDet S t) M hr).1
  | running h =>
    exfalso
    rcases detRun_running_inv (truncateDet S t) M hr with ⟨hlen, x, y, hSq⟩
    have hlt : ¬ h.length < t := by omega
    unfold truncateDet at hSq
    cases hS : S h with
    | halt _ => simp [hS] at hSq
    | query _ _ => simp [hS, hlt] at hSq

lemma truncateDet_agrees_of_halted {m : Model} {n : ℕ} (S : DetStrategy m n) (t : ℕ)
    (M : Matching m n) {k s h out} (hrun : detRun S M k = .halted s h out) (hst : s ≤ t) :
    (∀ j ≤ s, detRun (truncateDet S t) M j = detRun S M j) ∧
    (∀ j < s, detQueryAt (truncateDet S t) M j = detQueryAt S M j) := by
  have hself := (detRun_halted_inv S M hrun).2.2.2
  have hrun_eq : ∀ j ≤ s, detRun (truncateDet S t) M j = detRun S M j := by
    intro j
    induction j with
    | zero =>
      intro _
      by_cases hs0 : s = 0
      · subst hs0
        have hS0 := (detRun_halted_inv S M hself).2.2.1
        have hnil : h = [] := List.eq_nil_of_length_eq_zero (detRun_halted_inv S M hself).2.1
        subst hnil
        simp [detRun, truncateDet, hS0]
      · have h0lt : 0 < s := Nat.pos_of_ne_zero hs0
        rcases detRun_running_of_lt_halted S M hself h0lt with ⟨h₀, hr₀⟩
        have h0t : 0 < t := by omega
        have hnil : h₀ = [] := List.eq_nil_of_length_eq_zero (detRun_running_inv S M hr₀).1
        subst hnil
        rcases detRun_running_inv S M hr₀ with ⟨_, x, y, hS0⟩
        simp [detRun, truncateDet, h0t, hS0]
    | succ j ih =>
      intro hj
      have hjlt : j < s := by omega
      have hprev := ih (Nat.le_of_succ_le hj)
      rcases detRun_running_of_lt_halted S M hself hjlt with ⟨hj_hist, hrj⟩
      rcases detRun_running_inv S M hrj with ⟨hlenj, x, y, hSj⟩
      have hjt : hj_hist.length < t := by omega
      have htr_j : truncateDet S t hj_hist = .query x y := by simp [truncateDet, hSj, hjt]
      simp only [detRun, hprev, hrj, htr_j, hSj]
      set h' := hj_hist ++ [edgeAnswer M x y]
      have hlen' : h'.length = j + 1 := by simp [h', hlenj]
      cases hS' : S h' with
      | halt o =>
        simp [truncateDet, hS']
      | query x' y' =>
        -- Since `S` halts at `s`, if `S h'` is still querying then `j + 1 < s ≤ t`.
        have hj1_lt_s : j + 1 < s := by
          by_contra hge
          have heq : j + 1 = s := by omega
          subst heq
          have hrun_s : detRun S M (j + 1) = .running h' := by simp [detRun, hrj, hSj, hS', h']
          rw [hself] at hrun_s
          exact nomatch hrun_s
        have hj1_lt : h'.length < t := by omega
        simp [truncateDet, hS', hj1_lt]
  refine ⟨hrun_eq, fun j hj => ?_⟩
  have hr := hrun_eq j (le_of_lt hj)
  rcases detRun_running_of_lt_halted S M hself hj with ⟨hj_hist, hrj⟩
  rcases detRun_running_inv S M hrj with ⟨hlenj, x, y, hSj⟩
  have hjt : hj_hist.length < t := by omega
  simp [detQueryAt, hr, hrj, truncateDet, hSj, hjt]

/-- Randomized greedy strategy truncated to worst-case query cap `t`. -/
noncomputable def truncatedGreedyStrategy (m : Model) (n t : ℕ) : RandStrategy m n where
  Coin := GreedyCoin m n
  meas := ⊤
  μ := greedyMeasure m n
  prob := greedyMeasure_isProbability m n
  strat := fun ω => truncateDet (greedyDet ω) t
  measurable_action := fun _ _ => trivial

lemma truncatedGreedyStrategy_cap (m : Model) (n t : ℕ) (ω : GreedyCoin m n) (M : Matching m n) :
    detCost ((truncatedGreedyStrategy m n t).strat ω) M ≤ (t : ENNReal) :=
  truncateDet_cost_le (greedyDet ω) t M

lemma truncatedGreedyStrategy_success_ge (m : Model) (n t : ℕ) (M : Matching m n) :
    1 - exceedProbOn (greedyStrategy m n) M (t : ℝ) ≤
      reconstructProbOn (truncatedGreedyStrategy m n t) M ∧
    1 - exceedProbOn (greedyStrategy m n) M (t : ℝ) ≤
      clearProbOn (truncatedGreedyStrategy m n t) M := by
  letI : MeasurableSpace (GreedyCoin m n) := ⊤
  letI := greedyMeasure_isProbability m n
  let E : Set (GreedyCoin m n) := {ω | ENNReal.ofReal (t : ℝ) < detCost (greedyDet ω) M}
  have hE_compl : Eᶜ ⊆ {ω | detReconstructs (truncateDet (greedyDet ω) t) M} ∧
      Eᶜ ⊆ {ω | detCleared (truncateDet (greedyDet ω) t) M} := by
    constructor <;> intro ω hω
    · have hle : detCost (greedyDet ω) M ≤ (t : ENNReal) := by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, E, ENNReal.ofReal_natCast] at hω
        exact hω
      have htr := greedyDet_trace M ω
      have hcost := greedyDet_cost_eq M ω
      have hst : cumQueries M ω n ≤ t := by
        rw [hcost] at hle
        exact_mod_cast hle
      have hag := (truncateDet_agrees_of_halted (greedyDet ω) t M htr.1 hst).1
        (cumQueries M ω n) le_rfl
      rw [htr.1] at hag
      exact ⟨cumQueries M ω n, cumQueries M ω n, cumHist M ω n, hag⟩
    · have hle : detCost (greedyDet ω) M ≤ (t : ENNReal) := by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, E, ENNReal.ofReal_natCast] at hω
        exact hω
      have htr := greedyDet_trace M ω
      have hcost := greedyDet_cost_eq M ω
      have hst : cumQueries M ω n ≤ t := by
        rw [hcost] at hle
        exact_mod_cast hle
      have hagq := (truncateDet_agrees_of_halted (greedyDet ω) t M htr.1 hst).2
      intro x
      rcases greedyDet_cleared M ω x with ⟨j, q, hq, hmatch⟩
      have hj_lt : j < cumQueries M ω n := by
        by_contra hge
        have hnone := detQueryAt_none_of_halted (greedyDet ω) M htr.1 (not_lt.mp hge)
        rw [hnone] at hq
        exact nomatch hq
      exact ⟨j, q, by rw [hagq j hj_lt, hq], hmatch⟩
  have hcompl_prob :
      (greedyMeasure m n Eᶜ).toReal = 1 - exceedProbOn (greedyStrategy m n) M (t : ℝ) := by
    have hEmeas : MeasurableSet E := trivial
    rw [prob_compl_eq_one_sub hEmeas, ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    rfl
  constructor
  · rw [← hcompl_prob]
    unfold reconstructProbOn truncatedGreedyStrategy
    exact ENNReal.toReal_mono (measure_ne_top (greedyMeasure m n) _) (measure_mono hE_compl.1)
  · rw [← hcompl_prob]
    unfold clearProbOn truncatedGreedyStrategy
    exact ENNReal.toReal_mono (measure_ne_top (greedyMeasure m n) _) (measure_mono hE_compl.2)

/-- Point masses of the coins of `mixedStrategy`, for `s ∈ [0, 1]`: `none` (halt immediately,
`0` queries) has mass `1 - s`, and the coins of `greedyStrategy m n` share mass `s` equally. -/
noncomputable def mixedWeight (m : Model) (n : ℕ) (s : ℝ) : Option (GreedyCoin m n) → ENNReal
  | none => ENNReal.ofReal (1 - s)
  | some _ => ENNReal.ofReal s * (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹

lemma mixedWeight_sum_one (m : Model) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ o : Option (GreedyCoin m n), mixedWeight m n s o = 1 := by
  have hpos : 0 < Fintype.card (GreedyCoin m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  have hne0 : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have htop : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Fintype.sum_option]
  simp only [mixedWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hne0 htop, mul_one,
    ← ENNReal.ofReal_add (by linarith) hs0]
  have h1 : 1 - s + s = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

noncomputable def mixedStrategy (m : Model) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    RandStrategy m n where
  Coin := Option (GreedyCoin m n)
  meas := ⊤
  μ := discreteMeasure (mixedWeight m n s)
  prob := discreteMeasure_isProbability _ (mixedWeight_sum_one m n hs0 hs1)
  strat := fun o => match o with
    | none => fun _ => .halt none
    | some ω => greedyDet ω
  measurable_action := fun _ _ => trivial

lemma mixedStrategy_reconstructProbOn (m : Model) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Matching m n) :
    reconstructProbOn (mixedStrategy m n hs0 hs1) M = s := by
  have hpos : 0 < Fintype.card (GreedyCoin m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  have hne0 : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have htop : (Fintype.card (GreedyCoin m n) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  unfold reconstructProbOn mixedStrategy
  rw [discreteMeasure_apply, Fintype.sum_option]
  have hnone : ¬ detReconstructs (fun _ : List Bool => Action.halt (m := m) (n := n) none) M := by
    rintro ⟨k, s', h, hrun⟩
    have h0 : detRun (fun _ : List Bool => Action.halt (m := m) (n := n) none) M 0 =
        .halted 0 [] none := rfl
    have hmono := detRun_halted_mono _ M h0 k (Nat.zero_le k)
    rw [hrun] at hmono
    cases hmono
  simp only [Set.mem_ofPred_eq, hnone, ↓reduceIte, zero_add]
  have hsome : ∀ ω : GreedyCoin m n,
      (if detReconstructs (greedyDet ω) M then mixedWeight m n s (some ω) else 0) =
        ENNReal.ofReal s * (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹ := by
    intro ω
    simp [greedyDet_reconstructs M ω, mixedWeight]
  simp only [hsome, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hne0 htop, mul_one, ENNReal.toReal_ofReal hs0]

lemma mixedStrategy_expectedCostOn (m : Model) (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (M : Matching m n) :
    expectedCostOn (mixedStrategy m n hs0 hs1) M = ENNReal.ofReal (s * AVal m n) := by
  have hpos : 0 < Fintype.card (GreedyCoin m n) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  have hcardR : (0 : ℝ) < (Fintype.card (GreedyCoin m n) : ℝ) := by exact_mod_cast hpos
  unfold expectedCostOn mixedStrategy
  rw [lintegral_discreteMeasure, Fintype.sum_option]
  have hcost0 : detCost (fun _ : List Bool => Action.halt (m := m) (n := n) none) M = 0 := by
    have h0 : detRun (fun _ : List Bool => Action.halt (m := m) (n := n) none) M 0 =
        .halted 0 [] none := rfl
    simpa using detCost_eq_of_halted _ M h0
  simp only [hcost0, mul_zero, zero_add, mixedWeight, greedyDet_cost_eq M]
  have hfac :
      ∑ ω : GreedyCoin m n,
          ENNReal.ofReal s * (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹ *
            (cumQueries M ω n : ENNReal) =
        ENNReal.ofReal s *
          ((∑ ω : GreedyCoin m n, (cumQueries M ω n : ENNReal)) *
            (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, mul_comm (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹ _, ← mul_assoc]
  rw [hfac]
  have havg :
      (∑ ω : GreedyCoin m n, (cumQueries M ω n : ENNReal)) *
          (Fintype.card (GreedyCoin m n) : ENNReal)⁻¹ =
        ENNReal.ofReal (AVal m n) := by
    rw [← greedy_avg_cost_eq_AVal M, ENNReal.ofReal_div_of_pos hcardR,
      ENNReal.ofReal_sum_of_nonneg (fun ω _ => Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      div_eq_mul_inv]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => (ENNReal.ofReal_natCast _).symm
  rw [havg, ← ENNReal.ofReal_mul hs0]

end MatchingQueryComplexity
