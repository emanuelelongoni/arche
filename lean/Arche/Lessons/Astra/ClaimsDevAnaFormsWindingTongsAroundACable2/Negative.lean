import Arche.Lessons.Forms.Winding

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Negative
open scoped ContDiff
open Arche.Lessons.Forms.Winding

def AllExact (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) :=
  ∀ W : E → E →L[ℝ] ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ W x) →
    (∀ x ∈ s, ∀ u v, fderiv ℝ W x u v = fderiv ℝ W x v u) →
    ∃ f : E → ℝ, (∀ x ∈ s, ContDiffAt ℝ ∞ f x) ∧ ∀ x ∈ s, fderiv ℝ f x = W x

/-- Pull the angular form back by a linear projection. A primitive would restrict along
the section to a primitive on the punctured plane, contradicting the unit period. -/
private theorem obstruction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E →L[ℝ] ℂ) (i : ℂ →L[ℝ] E) (hi : ∀ z, p (i z) = z) :
    ¬ AllExact E {x | p x ≠ 0} := by
  let B : ℂ →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E ℂ ℝ).flip p).comp
      (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ) L).comp (ContinuousLinearMap.mul ℝ ℂ))
  let W : E → E →L[ℝ] ℝ := fun x => B (p x)⁻¹
  have sm (x : E) (hx : p x ≠ 0) : ContDiffAt ℝ ∞ W x := by
    exact B.contDiff.contDiffAt.comp x
      ((show ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (p x) by fun_prop).comp x p.contDiff.contDiffAt)
  have cl (x : E) (hx : p x ≠ 0) (u v : E) : fderiv ℝ W x u v = fderiv ℝ W x v u := by
    have dW : HasFDerivAt W _ x := B.hasFDerivAt.comp x
      (((hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ).comp x p.hasFDerivAt)
    rw [dW.fderiv]
    change L (p u * (-(p x ^ 2)⁻¹) * p v) = L (p v * (-(p x ^ 2)⁻¹) * p u)
    congr 1
    ring
  intro h
  obtain ⟨f, hf, df⟩ := h W sm cl
  have mem (z : ℂ) (hz : z ≠ 0) : i z ∈ {x | p x ≠ 0} := by
    change p (i z) ≠ 0
    rwa [hi]
  have e : period angle = 0 := by
    apply exactZero angle (f ∘ i) (fun z hz =>
      (hf _ (mem z hz)).comp z i.contDiff.contDiffAt)
    intro z hz v
    rw [fderiv_comp z ((hf _ (mem z hz)).differentiableAt (by simp))
      i.differentiableAt, df _ (mem z hz), i.fderiv, ContinuousLinearMap.comp_apply]
    change L ((p (i z))⁻¹ * p (i v)) = L (z⁻¹ * v)
    rw [hi, hi]
  exact one_ne_zero (unitPeriod.symm.trans e)

theorem negative :
    ¬ AllExact ℂ {z | z ≠ 0} ∧ ¬ AllExact (ℂ × ℝ) {z | z.1 ≠ 0} :=
  ⟨obstruction (.id ℝ ℂ) (.id ℝ ℂ) (fun _ => rfl),
   obstruction (.fst ℝ ℂ ℝ) (.inl ℝ ℂ ℝ) (fun _ => rfl)⟩

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Negative
