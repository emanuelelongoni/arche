import Arche.Lessons.Degree.HairyBallDegree
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Fold
open Arche.Lessons.Degree.Degree Metric Set Complex
open scoped ContDiff Topology

def F (z : ℂ) : ℂ := ((z.re ^ 2 - 1 : ℝ) : ℂ) + (z.im : ℂ) * I

lemma sm : ContDiff ℝ ∞ F := (ofRealCLM.contDiff.comp ((reCLM.contDiff.pow 2).sub contDiff_const)).add ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const)

lemma jac (z : ℂ) : (fderiv ℝ F z).det = 2*z.re := by
  have h := (ofRealCLM.hasFDerivAt.comp z
    (((reCLM.hasFDerivAt (x:=z)).pow 2).sub_const 1)).add
    ((ofRealCLM.hasFDerivAt.comp z imCLM.hasFDerivAt).mul_const I)
  rw [show fderiv ℝ F z = _ from h.fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]

lemma roots (z : ℂ) : F z = I ↔ z = 1 + I ∨ z = -1 + I := by
  constructor
  · intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp [F, -ofReal_pow, -ofReal_sub] at a b
    have d : (z.re - 1)*(z.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp d with h | h
    · left; apply Complex.ext <;> simp [b]; linarith
    · right; apply Complex.ext <;> simp [b]; linarith
  · rintro (rfl|rfl) <;> norm_num [F]

lemma inside (z : ℂ) (h : F z = I) : z ∈ ball (0:ℂ) 3 := by
  rw [mem_ball_zero_iff]
  rcases (roots z).mp h with rfl|rfl <;>
    exact (norm_add_le _ _).trans_lt (by norm_num)



lemma good : Good F (ball 0 3) I := by
  refine ⟨isOpen_ball,isBounded_ball,sm.continuous.continuousOn,fun z hz h => ?_⟩
  exact hz.2 (by rw [isOpen_ball.interior_eq]; exact inside z h)

theorem foldMap : {z ∈ ball (0:ℂ) 3 | F z = I}.ncard = 2 ∧ deg F (ball 0 3) I = 0 := by
  have reg := regular sm good (by
    intro x _ h
    rw [jac]
    rcases (roots x).mp h with rfl|rfl <;> norm_num)
  have pts : {z ∈ ball (0:ℂ) 3 | F z = I} = {1 + I, -1 + I} := by
    apply Set.ext
    intro z
    exact (show (z ∈ ball 0 3 ∧ F z = I) ↔ F z = I from
      ⟨And.right,fun h => ⟨inside z h,h⟩⟩).trans (roots z)
  have ne : (1:ℂ)+I ≠ -1+I := by simp; norm_num
  rw [reg.2,pts,finsum_mem_insert _ (by simpa using ne) (by simp)]
  norm_num [ne,jac]

theorem zeroDegree : ∃ (f : ℂ → ℂ) (p : ℂ), ContinuousOn f (closedBall 0 3) ∧
    (∀ x ∈ sphere (0:ℂ) 3, f x ≠ p) ∧ deg f (ball 0 3) p = 0 ∧
    ∃ x ∈ closedBall (0:ℂ) 3, f x = p := by
  have h := (roots (1+I)).mpr (.inl rfl)
  exact ⟨F,I,sm.continuous.continuousOn,fun x hx eq => (mem_ball.mp (inside x eq)).ne (mem_sphere.mp hx),
    foldMap.2,_,ball_subset_closedBall (inside _ h),h⟩
end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Fold
