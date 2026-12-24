import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
The greedy rule for covering a set. A run is the list of the sets chosen so far, the latest
one first. It is a relation: whatever way ties are broken, the run obeys it.
-/

namespace Arche.Lessons.Approximate.SetCover
open Finset

variable {U ι : Type*} [Fintype U] [DecidableEq U]

/-- The elements covered by the chosen sets. -/
def covered (S : ι → Finset U) : List ι → Finset U
  | [] => ∅
  | i :: l => S i ∪ covered S l

/-- `S i` contains the most elements outside `C`. -/
def Best (S : ι → Finset U) (C : Finset U) (i : ι) : Prop :=
  ∀ j, #(S j \ C) ≤ #(S i \ C)

/-- A run of the greedy rule: each step takes a best set, and it is made only if some
element is not yet covered. -/
inductive Run (S : ι → Finset U) : List ι → Prop
  | nil : Run S []
  | cons {l : List ι} {i : ι} : Run S l → covered S l ≠ univ → Best S (covered S l) i →
      Run S (i :: l)

/-- A run that has stopped, because everything is covered. -/
def Finished (S : ι → Finset U) (l : List ι) : Prop := Run S l ∧ covered S l = univ

/-- `1 + 1/2 + ⋯ + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j : ℝ) + 1)

/-- The price of an element: `1/r` if it was covered together with `r` new elements in all. -/
noncomputable def price (S : ι → Finset U) : List ι → U → ℝ
  | [], _ => 0
  | i :: l, u => if u ∈ S i \ covered S l then 1 / (#(S i \ covered S l) : ℝ) else price S l u

variable {S : ι → Finset U}

/-- As long as an element is not covered, a best set covers at least one new element. -/
lemma new_pos (cover : ∀ u, ∃ i, u ∈ S i) {C : Finset U} (hC : C ≠ univ) {i : ι}
    (h : Best S C i) : 0 < #(S i \ C) := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ C := by
    by_contra h'; push Not at h'; exact hC (eq_univ_iff_forall.mpr h')
  obtain ⟨j, hj⟩ := cover u
  exact (card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hj, hu⟩⟩).trans_le (h j)

/-- The rule stops: a run makes at most `|U|` steps. -/
lemma stops (cover : ∀ u, ∃ i, u ∈ S i) {l : List ι} (h : Run S l) :
    l.length ≤ #(covered S l) := by
  induction h with
  | nil => simp
  | @cons l i _ hC hb ih =>
    have := new_pos cover hC hb
    have e : #(covered S (i :: l)) = #(S i \ covered S l) + #(covered S l) := by
      rw [covered, ← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]
    rw [List.length_cons, e]; omega

/-- As long as the rule has not finished, it can make a step. So it can be carried out. -/
lemma exists_finished [Finite ι] (cover : ∀ u, ∃ i, u ∈ S i) : ∃ l, Finished S l := by
  by_contra none
  have long : ∀ n, ∃ l, Run S l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], .nil, rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, e⟩ := ih
      have hC : covered S l ≠ univ := fun h => none ⟨l, hl, h⟩
      have : Nonempty ι := by
        by_contra hι
        exact hC (eq_univ_iff_forall.mpr fun u => absurd ⟨(cover u).choose⟩ hι)
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => #(S i \ covered S l)
      exact ⟨i :: l, .cons hl hC hi, by simp [e]⟩
  obtain ⟨l, hl, e⟩ := long (Fintype.card U + 1)
  have := (stops cover hl).trans (card_le_univ _)
  omega

/-- Step 1: the prices are positive, and together they give the number of the chosen sets. -/
lemma step1 (cover : ∀ u, ∃ i, u ∈ S i) {l : List ι} (h : Run S l) :
    (∀ u ∈ covered S l, 0 < price S l u) ∧ ∑ u ∈ covered S l, price S l u = l.length := by
  induction h with
  | nil => simp [covered]
  | @cons l i _ hC hb ih =>
    have r := new_pos cover hC hb
    have r' : (0 : ℝ) < #(S i \ covered S l) := by exact_mod_cast r
    constructor
    · intro u hu
      rw [price]
      split_ifs with hn
      · positivity
      · refine ih.1 u ?_
        rw [covered, mem_union] at hu
        rw [mem_sdiff] at hn
        tauto
    · rw [covered, ← sdiff_union_self_eq_union, sum_union sdiff_disjoint]
      have a : ∑ u ∈ S i \ covered S l, price S (i :: l) u = 1 := by
        rw [sum_congr rfl fun u hu => by rw [price, ite_eq_left hu], sum_const, nsmul_eq_mul]
        field_simp
      have b : ∑ u ∈ covered S l, price S (i :: l) u = l.length := by
        rw [← ih.2]
        exact sum_congr rfl fun u hu => by
          rw [price, ite_eq_right fun h => (mem_sdiff.mp h).2 hu]
      rw [a, b, List.length_cons]; push_cast; ring

lemma H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

/-- If `t` elements of a set are covered in one step, while `a + t` were not covered before,
each of them pays at most as much as `1/(a+1)`, …, `1/(a+t)` allow. -/
lemma block (a t : ℕ) : (t : ℝ) * (1 / ((a : ℝ) + t)) ≤ H (a + t) - H a := by
  rw [H, H, sum_range_add, add_sub_cancel_left]
  calc (t : ℝ) * (1 / ((a : ℝ) + t)) = ∑ _j ∈ range t, 1 / ((a : ℝ) + t) := by simp
    _ ≤ _ := sum_le_sum fun j hj => by
      have : (j : ℝ) + 1 ≤ t := by exact_mod_cast mem_range.mp hj
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Step 2, at any time of the run: the elements of `S j` that are covered so far have paid at
most the terms `1/m` with `m` larger than the number of its elements still not covered. -/
lemma paid (cover : ∀ u, ∃ i, u ∈ S i) {l : List ι} (h : Run S l) (j : ι) :
    ∑ u ∈ S j ∩ covered S l, price S l u ≤ H #(S j) - H #(S j \ covered S l) := by
  induction h with
  | nil => simp [covered]
  | @cons l i _ hC hb ih =>
    set C := covered S l
    set N := S j ∩ (S i \ C)
    have r' : (0 : ℝ) < #(S i \ C) := by exact_mod_cast new_pos cover hC hb
    have split : S j ∩ covered S (i :: l) = N ∪ (S j ∩ C) := by
      ext u; simp only [covered, N, C, mem_inter, mem_union, mem_sdiff]; tauto
    have dis : Disjoint N (S j ∩ C) := by
      rw [disjoint_left]; intro u; simp only [N, mem_inter, mem_sdiff]; tauto
    have rest : S j \ C = (S j \ covered S (i :: l)) ∪ N := by
      ext u; simp only [covered, N, C, mem_inter, mem_union, mem_sdiff]; tauto
    have dis' : Disjoint (S j \ covered S (i :: l)) N := by
      rw [disjoint_left]; intro u; simp only [covered, N, mem_inter, mem_union, mem_sdiff]; tauto
    have count : #(S j \ C) = #(S j \ covered S (i :: l)) + #N := by
      rw [← card_union_of_disjoint dis', ← rest]
    have new : ∑ u ∈ N, price S (i :: l) u = #N * (1 / (#(S i \ C) : ℝ)) := by
      rw [sum_congr rfl fun u hu => by rw [price, ite_eq_left (mem_inter.mp hu).2], sum_const,
        nsmul_eq_mul]
    have old : ∑ u ∈ S j ∩ C, price S (i :: l) u = ∑ u ∈ S j ∩ C, price S l u :=
      sum_congr rfl fun u hu => by
        rw [price, ite_eq_right fun h => (mem_sdiff.mp h).2 (mem_inter.mp hu).2]
    have share : #N * (1 / (#(S i \ C) : ℝ)) ≤
        H #(S j \ C) - H #(S j \ covered S (i :: l)) := by
      rw [count]
      refine le_trans ?_ (block _ _)
      rcases Nat.eq_zero_or_pos #N with h0 | h0
      · simp [h0]
      · have : (#(S j \ covered S (i :: l)) : ℝ) + #N ≤ #(S i \ C) := by
          exact_mod_cast count ▸ hb j
        have p : (0 : ℝ) < #N := by exact_mod_cast h0
        gcongr
    rw [split, sum_union dis, new, old]
    linarith

/-- Step 2: together the elements of `S j` pay at most `1 + 1/2 + ⋯ + 1/s`. -/
lemma step2 (cover : ∀ u, ∃ i, u ∈ S i) {l : List ι} (h : Finished S l) (j : ι) :
    ∑ u ∈ S j, price S l u ≤ H #(S j) := by
  have := paid cover h.1 j
  rw [h.2, inter_univ, show S j \ univ = ∅ by simp] at this
  simpa [H] using this

/-- The harmonic sum is at most `1 + ln d`. -/
lemma H_le_log {d : ℕ} (hd : 1 ≤ d) : H d ≤ 1 + Real.log d := by
  induction d, hd using Nat.le_induction with
  | base => simp [H]
  | succ n hn ih =>
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := sum_range_succ _ _
    have b := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) n0.ne'] at b
    have c : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    rw [e]; push_cast; linarith

omit [Fintype U] in
/-- An element in several sets is counted at least once. -/
lemma overlap (T : Finset ι) {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) :
    ∑ u ∈ T.biUnion S, p u ≤ ∑ i ∈ T, ∑ u ∈ S i, p u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have := sum_union_inter (s₁ := S i) (s₂ := T.biUnion S) (f := p)
    have := sum_nonneg (s := S i ∩ T.biUnion S) fun u _ => hp u
    linarith

/-- comb.approx.set-cover.proof. `k` is the least number of the given sets with union `U`, `d` the
largest number of elements of one of them, and `l` any finished run of the greedy rule. Such a
run exists, and every run stops after at most `|U|` steps. -/
theorem greedy {ι : Type*} [Fintype ι] [Nonempty U] (S : ι → Finset U)
    (cover : ∀ u, ∃ i, u ∈ S i) {k d : ℕ}
    (hk : IsLeast {n | ∃ T : Finset ι, #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ S i} k)
    (hd : IsGreatest (Set.range fun i => #(S i)) d) :
    (∃ l, Finished S l) ∧ (∀ l, Run S l → l.length ≤ Fintype.card U) ∧
    ∀ l, Finished S l →
      (l.length : ℝ) ≤ (∑ j ∈ Icc 1 d, 1 / (j : ℝ)) * k ∧
      (∑ j ∈ Icc 1 d, 1 / (j : ℝ)) * k ≤ (1 + Real.log d) * k ∧
      (l.length : ℝ) ≤ (1 + Real.log (Fintype.card U)) * k := by
  refine ⟨exists_finished cover, fun l h => (stops cover h).trans (card_le_univ _), ?_⟩
  intro l h
  have d1 : 1 ≤ d := by
    obtain ⟨i, hi⟩ := cover (Classical.arbitrary U)
    exact (card_pos.mpr ⟨_, hi⟩ : 0 < #(S i)).trans_le (hd.2 ⟨i, rfl⟩)
  have dU : d ≤ Fintype.card U := by
    obtain ⟨i, rfl⟩ := hd.1; exact card_le_univ _
  have hH : ∑ j ∈ Icc 1 d, 1 / (j : ℝ) = H d := by
    have := sum_Ico_add' (fun j : ℕ => 1 / (j : ℝ)) 0 d 1
    rw [H, range_eq_Ico]
    simpa [Ico_add_one_right_eq_Icc] using this.symm
  obtain ⟨T, hT, cov⟩ := hk.1
  -- Step 3
  have s1 := step1 cover h.1
  rw [h.2] at s1
  have main : (l.length : ℝ) ≤ H d * k := by
    calc (l.length : ℝ) = ∑ u, price S l u := s1.2.symm
      _ ≤ ∑ u ∈ T.biUnion S, price S l u := by
        rw [show T.biUnion S = univ from eq_univ_iff_forall.mpr fun u => by simpa using cov u]
      _ ≤ ∑ i ∈ T, ∑ u ∈ S i, price S l u :=
        overlap T fun u => (s1.1 u (mem_univ u)).le
      _ ≤ ∑ _i ∈ T, H d := sum_le_sum fun i _ =>
        (step2 cover h i).trans (H_mono (hd.2 ⟨i, rfl⟩))
      _ = H d * k := by rw [sum_const, hT, nsmul_eq_mul, mul_comm]
  have lg : H d * k ≤ (1 + Real.log d) * k :=
    mul_le_mul_of_nonneg_right (H_le_log d1) (Nat.cast_nonneg k)
  rw [hH]
  refine ⟨main, lg, main.trans (lg.trans ?_)⟩
  have : (0 : ℝ) < d := by exact_mod_cast d1
  have : (d : ℝ) ≤ Fintype.card U := by exact_mod_cast dU
  gcongr

end Arche.Lessons.Approximate.SetCover
