import Arche.Lessons.Forms.Winding
noncomputable section
open Complex Arche.Lessons.Forms.Winding
open scoped ContDiff
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Radius

theorem certificate (W : Form) (hw : ∀ z ≠ 0, ContDiffAt ℝ ∞ W z)
    (hc : ∀ z ≠ 0, extDeriv W z = 0)
    (h : (∫ t in (0:ℝ)..1, atV W (2*circle t) (2*circle t*P)) = 0) :
    ∃ f : ℂ → ℝ, (∀ z ≠ 0, ContDiffAt ℝ ∞ f z) ∧
      ∀ z ≠ 0, ∀ v, fderiv ℝ f z v = atV W z v := by
  obtain ⟨g,hg,dg⟩ := primitive W hw hc
  let a := Complex.log 2
  have expa : cexp a = 2 := Complex.exp_log (by norm_num)
  have sm : ContDiff ℝ ∞ (fun z => g (a+z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have d (z : ℂ) : fderiv ℝ (fun w => g (a+w)) z P =
      atV W (2*cexp z) (2*cexp z*P) := by
    have q := (hg.differentiable (by simp) (a+z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_add a)
    change fderiv ℝ (g ∘ HAdd.hAdd a) z P = _
    rw [q.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, dg,
      exp_add,expa,mul_comm P]
  have hi := along _ sm
  simp only [d,add_zero] at hi
  have ep : g (a+P) - g a = 0 := hi.symm.trans h
  have eq (z : ℂ) : fderiv ℝ g (z+P) = fderiv ℝ g z := by
    ext v
    rw [dg,dg,exp_periodic z]
  have diff (z : ℂ) : HasFDerivAt (fun u => g (u+P) - g u) (0 : ℂ →L[ℝ] ℝ) z := by
    have h' := hg.differentiable (by simp)
    have b := ((h' (z+P)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const P)).sub
      (h' z).hasFDerivAt
    rw [eq] at b
    simp [Function.comp_def] at b
    exact b
  apply descend W g hg dg
  intro z
  exact sub_eq_zero.mp ((is_const_of_fderiv_eq_zero (fun u => (diff u).differentiableAt)
    (fun u => (diff u).fderiv) z a).trans ep)
end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Radius
