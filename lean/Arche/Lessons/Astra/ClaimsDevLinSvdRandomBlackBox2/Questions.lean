import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox2.Questions

open Matrix LinearMap Submodule

abbrev V := Fin 3 → ℝ

def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 2, 2, 0; 0, 0, 1]

def Suffice (x y : V) : Prop :=
  span ℝ ({A *ᵥ x, A *ᵥ y} : Set V) = LinearMap.range A.mulVecLin

private lemma test (x y : V) :
    Suffice x y ↔ ∀ z : V, ∃ a b : ℝ, a • (A *ᵥ x) + b • (A *ᵥ y) = A *ᵥ z := by
  constructor
  · intro h z
    apply mem_span_pair.mp
    rw [show span ℝ ({A *ᵥ x, A *ᵥ y} : Set V) = _ from h]
    exact ⟨z, rfl⟩
  · intro h
    apply le_antisymm
    · apply span_le.mpr
      rintro u (rfl | hu)
      · exact ⟨x, rfl⟩
      · rw [Set.mem_singleton_iff] at hu
        exact ⟨y, hu.symm⟩
    · rintro _ ⟨z, rfl⟩
      exact mem_span_pair.mpr (h z)

private lemma kernel : LinearMap.ker A.mulVecLin = span ℝ ({![1,-1,0]} : Set V) := by
  ext z
  rw [mem_ker, mem_span_singleton]
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₂ := congrFun h 2
    simp [A, mulVec, dotProduct, Fin.sum_univ_three] at h₀ h₂
    refine ⟨z 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨a, rfl⟩
    rw [map_smul]
    funext i
    fin_cases i <;> simp [A]

/-- The second and third pairs suffice. The missing coordinate witnesses failure for each other pair. -/
theorem which_questions_suffice :
    Module.finrank ℝ (LinearMap.range A.mulVecLin) = 2 ∧
    LinearMap.ker A.mulVecLin = span ℝ ({![1,-1,0]} : Set V) ∧
    ¬ Suffice ![1,0,0] ![0,1,0] ∧
    Suffice ![1,0,0] ![0,0,1] ∧
    Suffice ![1,0,1] ![0,1,0] ∧
    ¬ Suffice ![1,-1,0] ![0,0,1] := by
  refine ⟨?_, kernel, ?_, ?_, ?_, ?_⟩
  · have hn : (![1,-1,0] : V) ≠ 0 := by
      intro e
      simpa using congrFun e 0
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [kernel, finrank_span_singleton hn] at h
    simp at h
    omega
  · intro h
    obtain ⟨a,b,e⟩ := (test _ _).mp h ![0,0,1]
    have := congrFun e 2
    simp [A, mulVec, dotProduct, Fin.sum_univ_three] at this
  · apply (test _ _).mpr
    intro z
    refine ⟨z 0 + z 1, z 2, ?_⟩
    funext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · apply (test _ _).mpr
    intro z
    refine ⟨z 2, z 0 + z 1 - z 2, ?_⟩
    funext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · intro h
    obtain ⟨a,b,e⟩ := (test _ _).mp h ![1,0,0]
    have := congrFun e 0
    simp [A, mulVec, dotProduct, Fin.sum_univ_three] at this

end Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox2.Questions
