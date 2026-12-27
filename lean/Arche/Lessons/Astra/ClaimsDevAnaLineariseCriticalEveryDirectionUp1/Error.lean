import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Error
open Set Filter Topology

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) {a : E} (ha : a ∈ U) (f : E → ℝ)
    (h : DifferentiableOn ℝ f U) (d : DifferentiableAt ℝ (fderiv ℝ f) a)
    (x : E) (hx : a + x ∈ U) :
    let B := fderiv ℝ (fderiv ℝ f) a
    let r := fun y => f (a+y) - f a - fderiv ℝ f a y - B y y / 2
    DifferentiableAt ℝ r x ∧ ∀ k, fderiv ℝ r x k =
      fderiv ℝ f (a+x) k - fderiv ℝ f a k - B x k := by
  intro B r
  have hd (y) (hy : y ∈ U) := (h.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have hs : ∀ u v, B u v = B v u :=
    second_derivative_symmetric_of_eventually_of_real
      (Filter.eventually_of_mem (ho.mem_nhds ha) hd) d.hasFDerivAt
  have H := ((hd _ hx).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_add a)).sub_const (f a)
  have D := (H.sub (fderiv ℝ f a).hasFDerivAt).sub
    ((B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul ((2:ℝ)⁻¹))
  have eq : r = (fun y => f (a+y) - f a - fderiv ℝ f a y - (2:ℝ)⁻¹ • B y y) := by
    ext y; simp [r, div_eq_mul_inv,mul_comm]
  rw [eq]
  refine ⟨D.differentiableAt, fun k => ?_⟩
  refine (congrArg (fun L : E →L[ℝ] ℝ => L k) D.fderiv).trans ?_
  simp [hs k x]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Error
