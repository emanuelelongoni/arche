import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSpectralSymmetricTiltedEllipse1.Circle
open Real Matrix

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
noncomputable def u (t : ℝ) : Vec := ![cos t, sin t]
noncomputable def n (t : ℝ) : Vec := ![-sin t, cos t]
noncomputable def q (A : Mat) (t : ℝ) := (A *ᵥ u t) ⬝ᵥ u t

lemma rate (A : Mat) (hA : A.IsSymm) (t : ℝ) :
    HasDerivAt (q A) (2 * ((A *ᵥ u t) ⬝ᵥ n t)) t := by
  have row (i : Fin 2) :
      HasDerivAt (fun s => (A *ᵥ u s) i) ((A *ᵥ n t) i) t := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, u, n, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ((hasDerivAt_cos t).const_mul (A i 0)).add ((hasDerivAt_sin t).const_mul (A i 1))
  have sym : (A *ᵥ n t) ⬝ᵥ u t = (A *ᵥ u t) ⬝ᵥ n t := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  have h := ((row 0).mul (hasDerivAt_cos t)).add ((row 1).mul (hasDerivAt_sin t))
  unfold q
  simp only [dotProduct, Fin.sum_univ_two, u, n, Matrix.cons_val_zero,
    Matrix.cons_val_one] at sym h ⊢
  convert h using 1
  linarith

lemma decompose (v : Vec) (t : ℝ) :
    v = (v ⬝ᵥ u t) • u t + (v ⬝ᵥ n t) • n t := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, u, n]
  · linear_combination -v 0 * sin_sq_add_cos_sq t
  · linear_combination -v 1 * sin_sq_add_cos_sq t

theorem certificate (A : Mat) (hA : A.IsSymm) (t : ℝ) :
    HasDerivAt (q A) (2 * ((A *ᵥ u t) ⬝ᵥ n t)) t ∧
    (deriv (q A) t = 0 ↔ ∃ μ : ℝ, Module.End.HasEigenvector A.toLin' μ (u t)) := by
  refine ⟨rate A hA t, ?_⟩
  rw [(rate A hA t).deriv]
  constructor
  · intro hz
    have h : (A *ᵥ u t) ⬝ᵥ n t = 0 := by linarith
    refine ⟨q A t, Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change A *ᵥ u t = _
      simpa only [h, zero_smul, add_zero, q] using decompose (A *ᵥ u t) t
    · intro hu
      have hc : cos t = 0 := congrFun hu 0
      have hs : sin t = 0 := congrFun hu 1
      have := sin_sq_add_cos_sq t
      simp [hc,hs] at this
  · rintro ⟨μ, hm, _⟩
    have eq : A *ᵥ u t = μ • u t := Module.End.mem_eigenspace_iff.mp hm
    rw [eq, smul_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, u, n]
    right
    ring

end Arche.Lessons.Astra.ClaimsDevLinSpectralSymmetricTiltedEllipse1.Circle
