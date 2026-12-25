import Arche.Lessons.First.W4Topology.Fourteen

set_option autoImplicit false

open Set

namespace Arche.Developments.FromOutside

open Arche.Lessons.First.W4Topology.Fourteen (ByKC seven fourteen byKC_iff)

/-!
Certificate for the claim `m1` of `dev.top.nearness.touching.from-outside`, stated in the opening and
its pause. The definitions of the game and the lemmas for counting serve the drills too.
-/

/-- The first move of the game: all numbers that the set touches. A number `x` touches `A` if every
open interval with `x` inside contains a number of `A`. -/
def add (A : Set ℝ) : Set ℝ := {x | ∀ a b : ℝ, x ∈ Ioo a b → ∃ y ∈ Ioo a b, y ∈ A}

/-- A set of real numbers that arises from `A` by the two moves, in any order and as often as one
likes. -/
inductive Arises (A : Set ℝ) : Set ℝ → Prop
  | start : Arises A A
  | add {B : Set ℝ} : Arises A B → Arises A (add B)
  | swap {B : Set ℝ} : Arises A B → Arises A Bᶜ

/-- The first move is the closure on the real line. -/
theorem add_eq (A : Set ℝ) : add A = closure A := by
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hA⟩ := h (x - r) (x + r) ⟨by linarith, by linarith⟩
    exact ⟨y, hA, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]⟩
  · intro h a b hx
    obtain ⟨y, hA, hy⟩ := h (min (x - a) (b - x)) (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    rw [Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hy
    exact ⟨y, ⟨by linarith [hy.1.2], by linarith [hy.2.1]⟩, hA⟩

/-- The sets of the game are those that arise by closure and complement. -/
theorem arises_iff (A B : Set ℝ) : Arises A B ↔ ByKC A B := by
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | add _ ih => rw [add_eq]; exact .k ih
    | swap _ ih => exact .c ih
  · induction h with
    | start => exact .start
    | k _ ih => rw [← add_eq]; exact .add ih
    | c _ ih => exact .swap ih

/-- If the list of seven, `A, kA, iA, ikA, kiA, kikA, ikiA`, has the same members as `l`, then the
sets of the game are the members of `l` and their complements. -/
theorem arises_list {A : Set ℝ} {l : List (Set ℝ)} (h : ∀ B, B ∈ seven A ↔ B ∈ l) (B : Set ℝ) :
    Arises A B ↔ B ∈ l ++ l.map compl := by
  rw [arises_iff, byKC_iff, fourteen]
  simp only [List.mem_append, List.mem_map, h]

theorem ncard_list {α : Type*} {l : List α} (h : l.Nodup) : {b | b ∈ l}.ncard = l.length := by
  classical
  have e : {b | b ∈ l} = (l.toFinset : Set α) := by ext; simp
  rw [e, ncard_coe_finset, List.toFinset_card_of_nodup h]

/-- For bounded sets the complements are new, so the number of sets is twice the length of `l`. -/
theorem count {A : Set ℝ} {l : List (Set ℝ)} (h : ∀ B, B ∈ seven A ↔ B ∈ l) (hn : l.Nodup)
    (hb : ∀ B ∈ l, BddAbove B) : {B | Arises A B}.ncard = 2 * l.length := by
  have e : {B | Arises A B} = {B | B ∈ l ++ l.map compl} := ext (arises_list h)
  rw [e, ncard_list, List.length_append, List.length_map, two_mul]
  refine List.nodup_append.2 ⟨hn, hn.map compl_injective, ?_⟩
  rintro B hB C hC rfl
  obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
  exact not_bddAbove_univ (α := ℝ) (by rw [← union_compl_self D]; exact (hb D hD).union (hb _ hB))

theorem seven_interval (B : Set ℝ) : B ∈ seven (Ioo 0 1) ↔ B ∈ [Ioo (0 : ℝ) 1, Icc 0 1] := by
  have h1 : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  simp only [seven, isOpen_Ioo.interior_eq, h1, interior_Icc, List.mem_cons, List.not_mem_nil]
  tauto

theorem Claim1.certificate :
    -- the four steps of the opening
    (add (Ioo 0 1) = Icc 0 1 ∧ (Icc (0 : ℝ) 1)ᶜ = {x | x < 0 ∨ 1 < x} ∧
      add (Icc 0 1)ᶜ = {x | x ≤ 0 ∨ 1 ≤ x} ∧ (Ioo (0 : ℝ) 1)ᶜ = {x | x ≤ 0 ∨ 1 ≤ x}) ∧
    -- the other two sets do not change if one adds
    (add (Icc 0 1) = Icc 0 1 ∧ add (Ioo 0 1)ᶜ = (Ioo 0 1)ᶜ) ∧
    -- exactly these four arise, and they are different
    {B | Arises (Ioo 0 1) B} = {Ioo 0 1, Icc 0 1, (Ioo 0 1)ᶜ, (Icc 0 1)ᶜ} ∧
    {B | Arises (Ioo 0 1) B}.ncard = 4 := by
  have e : (Ioo (0 : ℝ) 1)ᶜ = {x | x ≤ 0 ∨ 1 ≤ x} := by
    ext x
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, mem_ofPred_eq]
  refine ⟨⟨?_, ?_, ?_, e⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [add_eq, closure_Ioo zero_ne_one]
  · ext x
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_ofPred_eq]
  · rw [add_eq, closure_compl, interior_Icc, e]
  · rw [add_eq, isClosed_Icc.closure_eq]
  · rw [add_eq, isOpen_Ioo.isClosed_compl.closure_eq]
  · ext B
    refine (arises_list seven_interval B).trans ?_
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, mem_insert_iff, mem_singleton_iff, eq_comm (b := B),
      or_assoc]
  · refine (count seven_interval ?_ ?_).trans rfl
    · have : Ioo (0 : ℝ) 1 ≠ Icc 0 1 := fun h =>
        lt_irrefl (0 : ℝ) (h ▸ left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Ioo (0 : ℝ) 1).1
      simp [this]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro B (rfl | rfl)
      exacts [bddAbove_Ioo, bddAbove_Icc]

end Arche.Developments.FromOutside
