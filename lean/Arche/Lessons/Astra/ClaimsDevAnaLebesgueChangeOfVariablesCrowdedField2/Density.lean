import Mathlib

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Density

def uniform : Measure ℝ := volume.restrict (Icc 0 1)

theorem constant :
    ∃ f : ℝ → ℝ, Continuous f ∧ uniform.map f {0} = 1 ∧
      ¬ ∃ g : ℝ → ℝ≥0∞, uniform.map f = volume.withDensity g := by
  have one : uniform.map (fun _ => (0:ℝ)) {0} = 1 := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton _)]
    simp [uniform,Real.volume_Icc]
  refine ⟨fun _ => 0,continuous_const,one,?_⟩
  rintro ⟨g,hg⟩
  rw [hg,withDensity_apply g (measurableSet_singleton _)] at one
  simp at one

lemma transfer (f g d : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hf : Measurable f) (hd : ∀ y ∈ s, HasDerivAt g (d y) y)
    (h : ∀ x ∈ Ioo 0 1, f x ∈ s ∧ g (f x) = x)
    (k : ∀ y ∈ s, g y ∈ Ioo 0 1 ∧ f (g y) = y) :
    uniform.map f = (volume.restrict s).withDensity (fun y => ENNReal.ofReal |d y|) := by
  ext t ht
  have eq : f ⁻¹' t ∩ Ioo 0 1 = g '' (t ∩ s) := by
    ext x
    constructor
    · rintro ⟨a,b⟩
      exact ⟨f x,⟨a,(h x b).1⟩,(h x b).2⟩
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨show f (g y) ∈ t by rwa [(k y b).2],(k y b).1⟩
  rw [Measure.map_apply hf ht,uniform, ← restrict_Ioo_eq_restrict_Icc,
      Measure.restrict_apply (hf ht),eq,withDensity_apply _ ht, Measure.restrict_restrict ht]
  have inj : InjOn g (t ∩ s) := fun x hx y hy e =>
    (k x hx.2).2.symm.trans ((congrArg f e).trans (k y hy.2).2)
  simpa using lintegral_image_eq_lintegral_abs_deriv_mul (f' := d) (ht.inter hs)
    (fun x hx => (hd x hx.2).hasDerivWithinAt) inj (fun _ => 1)

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Density
