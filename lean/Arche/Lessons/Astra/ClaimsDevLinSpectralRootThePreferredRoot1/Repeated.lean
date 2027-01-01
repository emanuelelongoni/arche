import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Repeated

theorem infinite (l : ℝ) (hl : 0 < l) :
    {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsSymm ∧ R^2 = Matrix.diagonal ![l,l]}.Infinite := by
  let R : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t => !![t, Real.sqrt (l-t^2); Real.sqrt (l-t^2), -t]
  have inj : Function.Injective R := fun _ _ h => congrArg (fun A => A 0 0) h
  refine ((Set.Ioo_infinite (Real.sqrt_pos.mpr hl)).image inj.injOn).mono ?_
  rintro _ ⟨t,⟨ht,hu⟩,rfl⟩
  have ht' : t ^ 2 < l := by
    nlinarith [Real.sq_sqrt hl.le]
  have h := Real.sq_sqrt (sub_nonneg.mpr ht'.le)
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R,Matrix.mul_apply,Fin.sum_univ_two] <;>
      nlinarith

theorem zero : ∀ R : Matrix (Fin 2) (Fin 2) ℝ, R.IsSymm → (R^2 = 0 ↔ R = 0) := by
  intro R h
  rw [sq,← Matrix.conjTranspose_mul_self_eq_zero (A := R)]
  simp [Matrix.IsSymm] at h
  simp [h]

end Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Repeated
