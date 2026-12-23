import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.AtMostN
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev O (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E ≃ₗᵢ[ℝ] E
def fixed (A : O E) := (A.toLinearEquiv.toLinearMap - LinearMap.id).ker
omit [FiniteDimensional ℝ E] in
lemma mem (A : O E) (x : E) : x ∈ fixed A ↔ A x = x := sub_eq_zero
abbrev Normal (E : Type) [Zero E] := {u : E // u ≠ 0}
def mirror (u : Normal E) := (ℝ ∙ u.val)ᗮ.reflection
def cost (A : O E) := finrank ℝ E - finrank ℝ (fixed A)

omit [FiniteDimensional ℝ E] in
lemma repair (A : O E) (ha : A ≠ 1) : ∃ u : Normal E, fixed A < fixed (mirror u * A) := by
  obtain ⟨x,hx⟩ : ∃ x, A x ≠ x := by
    by_contra! h
    exact ha (by ext x; exact h x)
  let u : Normal E := ⟨A x-x, sub_ne_zero.mpr hx⟩
  have mid : mirror u (A x+x) = A x+x := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right]
    change ⟪A x-x,A x+x⟫ = 0
    rw [inner_sub_left, inner_add_right, inner_add_right, A.inner_map_map,
      real_inner_comm x (A x)]
    ring
  have neg : mirror u (A x-x) = -(A x-x) := by
    apply reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [orthogonal_orthogonal]
    exact mem_span_singleton_self u.val
  have hit : x ∈ fixed (mirror u * A) := by
    rw [mem]
    change mirror u (A x) = x
    rw [map_add] at mid
    rw [map_sub] at neg
    linear_combination (norm := module) (1/2 : ℝ) • mid + (1/2 : ℝ) • neg
  refine ⟨u, ?_, fun h => hx ((mem A x).mp (h hit))⟩
  intro y hy
  rw [mem] at hy ⊢
  change mirror u (A y) = y
  rw [hy]
  apply reflection_mem_subspace_eq_self
  rw [mem_orthogonal_singleton_iff_inner_right]
  change ⟪A x-x,y⟫ = 0
  rw [inner_sub_left, ← hy, A.inner_map_map, hy, sub_self]

lemma upper (A : O E) : ∃ l : List (Normal E), l.length ≤ cost A ∧ (l.map mirror).prod = A := by
  by_cases h : A = 1
  · exact ⟨[], Nat.zero_le _, h.symm⟩
  obtain ⟨u,hu⟩ := repair A h
  have drop : cost (mirror u * A) < cost A := by
    have := finrank_lt_finrank_of_lt hu
    have := (fixed (mirror u * A)).finrank_le
    unfold cost
    omega
  obtain ⟨l,hl,e⟩ := upper (mirror u * A)
  refine ⟨u::l, by simp only [List.length_cons]; omega, ?_⟩
  rw [List.map_cons,List.prod_cons,e,← mul_assoc]
  simp [mirror, reflection_mul_reflection]
termination_by cost A

lemma lower (l : List (Normal E)) : cost (l.map mirror).prod ≤ l.length := by
  induction l with
  | nil =>
    have h : fixed (1 : O E) = ⊤ := eq_top_iff.mpr fun x _ => (mem _ x).mpr rfl
    change cost (1 : O E) ≤ 0
    unfold cost
    rw [h,finrank_top,Nat.sub_self]
  | cons u l ih =>
    let A := (l.map mirror).prod
    let H := (ℝ ∙ u.val)ᗮ
    have inc : fixed A ⊓ H ≤ fixed (mirror u * A) := by
      intro y hy
      rw [mem]
      change mirror u (A y) = y
      rw [(mem A y).mp hy.1]
      exact reflection_mem_subspace_eq_self hy.2
    have dim : 1 + finrank ℝ H = finrank ℝ E := by
      simpa [finrank_span_singleton u.property] using (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    have bound := finrank_mono inc
    have eq := finrank_sup_add_finrank_inf_eq (fixed A) H
    have le := (fixed A ⊔ H).finrank_le
    change cost A ≤ l.length at ih
    change cost (mirror u * A) ≤ l.length+1
    unfold cost at *
    omega

/-- grp.reflections.at-most-n.proof. A nonzero normal represents its unit direction. -/
theorem minimumLength (A : O E) :
    (∃ l : List (Normal E), l.length = cost A ∧ (l.map mirror).prod = A) ∧
    ∀ l : List (Normal E), (l.map mirror).prod = A → cost A ≤ l.length := by
  obtain ⟨l,h,rfl⟩ := upper A
  exact ⟨⟨l,le_antisymm h (lower l),rfl⟩,fun k e => e ▸ lower k⟩
end Arche.Lessons.Reflections.AtMostN
