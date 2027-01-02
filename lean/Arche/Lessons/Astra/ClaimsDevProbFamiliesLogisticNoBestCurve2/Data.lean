import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Criterion


namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Data

open Criterion Shared Matrix
noncomputable section

/-- Each row is (1,x) for yes or (−1,−x) for no. -/
def hasBest {n : ℕ} (Z : Matrix (Fin n) (Fin 2) ℝ) :=
  ∃ b : Fin 2 → ℝ, ∀ c, score (Z *ᵥ c) ≤ score (Z *ᵥ b)

lemma test {n : ℕ} (Z : Matrix (Fin n) (Fin 2) ℝ) :
    hasBest Z ↔ ∀ b, (∀ i, 0 ≤ (Z *ᵥ b) i) → Z *ᵥ b = 0 := by
  have eq : hasBest Z ↔ attained (LinearMap.range Z.mulVecLin) := by
    constructor
    · rintro ⟨b,h⟩
      exact ⟨_, ⟨b,rfl⟩, by rintro _ ⟨c,rfl⟩; exact h c⟩
    · rintro ⟨_,⟨b,rfl⟩,h⟩
      exact ⟨b,fun c => h _ ⟨c,rfl⟩⟩
  rw [eq, criterion]
  exact ⟨fun h b => h _ ⟨b,rfl⟩, by rintro h _ ⟨b,rfl⟩; exact h b⟩

theorem which_have_a_best :
    ¬ hasBest !![-1,-1; -1,-2; -1,-3; 1,4; 1,5] ∧
    hasBest !![-1,-1; -1,-3; 1,2; 1,4] ∧
    ¬ hasBest !![-1,-1; -1,-2; 1,2; 1,3] ∧
    hasBest !![-1,-1; -1,-2; 1,1; 1,2] := by
  simp only [test]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have z := h ![-3.5,1] (by intro i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have := congrFun z 0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  · intro b h
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at * <;> linarith
  · intro h
    have z := h ![-2,1] (by intro i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have := congrFun z 0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
  · intro b h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at * <;> linarith

end

end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Data
