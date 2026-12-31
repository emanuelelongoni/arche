import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Fixed

open Matrix ComplexConjugate

/-- For a real eigenvalue the determinant of M minus the scalar matrix
is a sum of two squared moduli. Thus both terms must vanish. -/
private theorem scalar_of_real_eigenvalue (M : specialUnitaryGroup (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (r : ℝ) (he : M.val *ᵥ v = (r : ℂ) • v) :
    M.val = (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp M.property
  have inv : star M.val = adjugate M.val := by
    calc
      _ = star M.val * (M.val * adjugate M.val) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, mem_unitaryGroup_iff'.mp hu, one_mul]
  rw [adjugate_fin_two] at inv
  have diag : conj (M.val 0 0) = M.val 1 1 := by simpa using congrFun (congrFun inv 0) 0
  have off : conj (M.val 1 0) = - M.val 0 1 := by simpa using congrFun (congrFun inv 0) 1
  have off' : M.val 0 1 = -conj (M.val 1 0) := by rw [off, neg_neg]
  have singular : (M.val - (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    refine exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, he, sub_self]
  simp [det_fin_two, ← diag, off'] at singular
  have zero : Complex.normSq (M.val 0 0 - (r : ℂ)) + Complex.normSq (M.val 1 0) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_zero, ← Complex.mul_conj, ← Complex.mul_conj,
      map_sub, Complex.conj_ofReal]
    linear_combination singular
  have a : M.val 0 0 = (r : ℂ) := sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    (by linarith [Complex.normSq_nonneg (M.val 0 0 - (r : ℂ)), Complex.normSq_nonneg (M.val 1 0)]))
  have b : M.val 1 0 = 0 := Complex.normSq_eq_zero.mp
    (by linarith [Complex.normSq_nonneg (M.val 0 0 - (r : ℂ)), Complex.normSq_nonneg (M.val 1 0)])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← diag, off', a, b]

/-- m2. Only the two central scalar matrices can preserve a nonzero pair ±v. -/
theorem certificate (M : specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (he : M.val *ᵥ v = v ∨ M.val *ᵥ v = -v) : M.val = 1 ∨ M.val = -1 := by
  rcases he with pos | neg
  · left
    simpa using scalar_of_real_eigenvalue M v hv 1 (by simpa using pos)
  · right
    simpa using scalar_of_real_eigenvalue M v hv (-1) (by simpa using neg)

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms1.Fixed
