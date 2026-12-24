import Arche.Lessons.SecondProofs.Tietze

namespace Arche.Lessons.SecondProofs.Separator
open Set

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

open Classical in
/-- The function on `A ∪ B` with the value 0 on `A` and the value 1 elsewhere, that is, on `B`. -/
noncomputable def two (A B : Set X) (x : ↥(A ∪ B)) : ℝ := if x.val ∈ A then 0 else 1

omit [TopologicalSpace X] in
lemma on_left (x : ↥(A ∪ B)) (h : x.val ∈ A) : two A B x = 0 := by simp [two, h]
omit [TopologicalSpace X] in
lemma on_right (dis : Disjoint A B) (x : ↥(A ∪ B)) (h : x.val ∈ B) : two A B x = 1 := by
  simp [two, disjoint_right.1 dis h]

/-- Step 1. The preimage of a closed set is empty, `A`, `B` or `A ∪ B`, so it is closed. -/
lemma two_continuous (hA : IsClosed A) (hB : IsClosed B) (dis : Disjoint A B) :
    Continuous (two A B) := by
  have cases (x : ↥(A ∪ B)) : (x.val ∈ A ∧ x.val ∉ B ∧ two A B x = 0) ∨
      (x.val ∈ B ∧ x.val ∉ A ∧ two A B x = 1) := x.property.elim
    (fun h => .inl ⟨h, disjoint_left.1 dis h, on_left x h⟩)
    (fun h => .inr ⟨h, disjoint_right.1 dis h, on_right dis x h⟩)
  refine continuous_iff_isClosed.2 fun S _ => ?_
  have pre (P : Set X) (hP : IsClosed P) (h : ∀ x : ↥(A ∪ B), two A B x ∈ S ↔ x.val ∈ P) :
      IsClosed (two A B ⁻¹' S) := by
    have : two A B ⁻¹' S = Subtype.val ⁻¹' P := Set.ext h
    rw [this]; exact hP.preimage continuous_subtypeVal
  by_cases h0 : (0:ℝ) ∈ S <;> by_cases h1 : (1:ℝ) ∈ S
  · refine pre (A ∪ B) (hA.union hB) fun x => ?_
    rcases cases x with ⟨a, -, c⟩ | ⟨a, -, c⟩ <;> simp [*]
  · refine pre A hA fun x => ?_
    rcases cases x with ⟨a, -, c⟩ | ⟨-, b, c⟩ <;> simp [*]
  · refine pre B hB fun x => ?_
    rcases cases x with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c, h0, h1]
  · refine pre ∅ isClosed_empty fun x => ?_
    rcases cases x with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [c, h0, h1]

/-- top.dyadic.separator.proof-by-extension. Urysohn's lemma: extend the function with two values. -/
theorem separate [NormalSpace X] (hA : IsClosed A) (hB : IsClosed B) (dis : Disjoint A B) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ A, g x = 0) ∧
      ∀ x ∈ B, g x = 1 := by
  obtain ⟨g, h1, h2⟩ := Tietze.unit_interval (hA.union hB) ⟨two A B, two_continuous hA hB dis⟩
    fun x => by
      change two A B x ∈ _
      unfold two; split_ifs <;> simp
  exact ⟨g, g.continuous, h1, fun x hx => (h2 ⟨x, .inl hx⟩).trans (on_left _ hx),
    fun x hx => (h2 ⟨x, .inr hx⟩).trans (on_right dis _ hx)⟩

end Arche.Lessons.SecondProofs.Separator
