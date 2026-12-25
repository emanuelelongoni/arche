import Arche.Developments.PercentsAdd.Basic

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.linearise.determinant.percents-add`, stated in the section
"Sums become products". `𝕜` is the field of the real or of the complex numbers.
-/

open NormedSpace (exp)

/-- The claim `m5`. Nothing is assumed about `AB` and `BA`. -/
theorem certificate {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (exp (A + B)).det = (exp A).det * (exp B).det ∧
    (exp A).det * (exp B).det = (exp A * exp B).det := by
  refine ⟨?_, (Matrix.det_mul _ _).symm⟩
  rw [matrix_det_exp, matrix_det_exp, matrix_det_exp, Matrix.trace_add,
    NormedSpace.exp_add_of_commute (Commute.all _ _)]

end Arche.Developments.PercentsAdd.Claim5
