import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearPerron

open Matrix 
noncomputable section

/-- A strictly positive real matrix has a positive eigenpair and all distinct
complex eigenvalues are smaller in modulus. -/
theorem perron {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ)
    (h : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ι → ℝ, v ≠ 0 ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = r • v ∧
      ∀ (t : ℂ) (z : ι → ℂ), z ≠ 0 → A.map Complex.ofReal *ᵥ z = t • z →
        t ≠ (r:ℂ) → ‖t‖ < r := by
  obtain ⟨r,hr,v,hv,he⟩ := Matrix.exists_mulVec_eq_smul_of_pos h
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨r,hr,v,fun h0 => (hv i).ne' (congrFun h0 i),hv,he,?_⟩
  intro t z hz ht hne
  exact lt_of_le_of_ne (Matrix.norm_le_of_mulVec_le_smul (fun i j => (h i j).le) hv he.le hz ht)
    (fun eq => hne (Matrix.eq_of_norm_eq_of_mulVec_eq_smul h hv he hz ht eq))

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearPerron
