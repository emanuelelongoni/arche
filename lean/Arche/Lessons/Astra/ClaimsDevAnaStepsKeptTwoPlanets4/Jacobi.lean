import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Jacobi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma smooth : Differentiable ℝ (fun M : E →L[ℝ] E => M.det) := by
  classical
  let b := Module.finBasis ℝ E
  have h (i j) : Differentiable ℝ (fun M : E →L[ℝ] E =>
      LinearMap.toMatrix b b M.toLinearMap i j) := by
    simp_rw [LinearMap.toMatrix_apply]
    change Differentiable ℝ (fun M : E →L[ℝ] E =>
      (b.coord i).toContinuousLinearMap (M (b j)))
    fun_prop
  change Differentiable ℝ (fun M : E →L[ℝ] E => LinearMap.det M.toLinearMap)
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  fun_prop

lemma at_id (A : E →L[ℝ] E) (tr : LinearMap.trace ℝ E A.toLinearMap = 0) :
    HasDerivAt (fun r : ℝ => (ContinuousLinearMap.id ℝ E + r • A).det) 0 0 := by
  classical
  let b := Module.finBasis ℝ E
  let B := LinearMap.toMatrix b b A.toLinearMap
  let q := (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C).det.divX.divX
  have tb : B.trace = 0 := (LinearMap.trace_eq_matrix_trace ℝ b _).symm.trans tr
  have e : (fun r : ℝ => (ContinuousLinearMap.id ℝ E + r • A).det) =
      fun r => 1 + q.eval r * r ^ 2 := by
    funext r
    change LinearMap.det (1 + r • A.toLinearMap) = _
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
    simpa [tb, q] using Matrix.det_one_add_smul r B
  rw [e]
  have dq : Differentiable ℝ (fun r => q.eval r) := q.differentiable
  simpa using! (((dq 0).hasDerivAt.mul ((hasDerivAt_id' (0 : ℝ)).pow 2)).const_add 1)

lemma zero {M : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {t : ℝ} {S : Set ℝ}
    (h : HasDerivWithinAt M (A.comp (M t)) S t) (tr : LinearMap.trace ℝ E A.toLinearMap = 0) :
    HasDerivWithinAt (fun r => (M r).det) 0 S t := by
  let P := fun r : ℝ => M t + r • (A.comp (M t))
  have hp : HasDerivAt P (A.comp (M t)) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (A.comp (M t))).const_add (M t))
  have e : P 0 = M t := by simp [P]
  have hp' : HasDerivAt (fun r => (P r).det) 0 0 := by
    have k (r : ℝ) : P r = (ContinuousLinearMap.id ℝ E + r • A).comp (M t) := rfl
    have detcomp (f g : E →L[ℝ] E) : (f.comp g).det = f.det * g.det :=
      LinearMap.det_comp f.toLinearMap g.toLinearMap
    simp_rw [k, detcomp]
    simpa only [zero_mul] using (at_id A tr).mul_const (M t).det
  have d := (smooth (M t)).hasFDerivAt
  have eq := (d.comp_hasDerivAt_of_eq 0 hp e.symm).unique hp'
  exact (d.comp_hasDerivWithinAt t h).congr_deriv eq

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Jacobi
