import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLogicSentencesValuesFourCards1.Tables
open MvPolynomial
universe u

/-- The variable set can be any finite set, with any chosen variable for the split. -/
theorem certificate (F ι : Type u) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
    (f : (ι → F) → F) :
    (∃! P : MvPolynomial ι F,
      (∀ i, P.degreeOf i ≤ Fintype.card F - 1) ∧ ∀ x, eval x P = f x) ∧
    (Fintype.card F = 2 → ∀ (i : ι) (x : ι → F),
      f x = x i * f (Function.update x i 1) + (1 - x i) * f (Function.update x i 0)) := by
  simp_rw [degreeOf_def]
  constructor
  · have h : f ∈ (restrictDegree ι F (Fintype.card F - 1)).map (evalₗ F ι) := by
      rw [map_restrict_dom_evalₗ]; trivial
    obtain ⟨P,hP,hf⟩ := Submodule.mem_map.mp h
    refine ⟨P,⟨(mem_restrictDegree_iff_sup ι _ _).mp hP, fun x => congrFun hf x⟩,?_⟩
    rintro Q ⟨hQ,he⟩
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_eq_zero
    · intro x
      rw [map_sub,he,show eval x P = f x from congrFun hf x,sub_self]
    · exact Submodule.sub_mem _ ((mem_restrictDegree_iff_sup ι _ _).mpr hQ) hP
  · intro two i x
    have cases : x i = 0 ∨ x i = 1 := by
      have h : x i ^ 2 = x i := two ▸ FiniteField.pow_card (x i)
      exact or_iff_not_imp_left.mpr fun nz =>
        mul_left_cancel₀ nz (by rw [mul_one,← sq,h])
    rcases cases with e|e
    · have : Function.update x i 0 = x := by rw [← e,Function.update_eq_self]
      simp [this,e]
    · have : Function.update x i 1 = x := by rw [← e,Function.update_eq_self]
      simp [this,e]
end Arche.Lessons.Astra.ClaimsDevLogicSentencesValuesFourCards1.Tables
