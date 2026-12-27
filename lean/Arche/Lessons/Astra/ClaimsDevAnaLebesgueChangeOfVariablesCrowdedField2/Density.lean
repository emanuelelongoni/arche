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

def affineDensity (_ : ℝ) : ℝ := 1/4
def squareDensity (y : ℝ) : ℝ := 1 / (2 * Real.sqrt y)

theorem images :
    uniform.map (fun x => 4*x+1) =
      (volume.restrict (Ioo 1 5)).withDensity (fun y => ENNReal.ofReal (affineDensity y)) ∧
    uniform.map (fun x => x^2) =
      (volume.restrict (Ioo 0 1)).withDensity (fun y => ENNReal.ofReal (squareDensity y)) ∧
    Continuous affineDensity ∧ ContinuousOn squareDensity (Ioo 0 1) ∧
    4 * affineDensity 2 = 1 ∧ 4 * squareDensity (1/16) = 8 ∧
    4 * squareDensity (1/4) = 4 := by
  refine ⟨?_,?_,continuous_const,?_,?_⟩
  · have hh := transfer (fun x => 4*x+1) (fun y => (y-1)/4) affineDensity
      (Ioo 1 5) measurableSet_Ioo (by fun_prop)
      (fun y _ => ((hasDerivAt_id' y).sub_const 1).div_const 4)
      (by rintro x ⟨a,b⟩; exact ⟨⟨by linarith,by linarith⟩,by ring⟩)
      (by rintro y ⟨a,b⟩; exact ⟨⟨by linarith,by linarith⟩,by ring⟩)
    simpa [affineDensity,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] using hh
  · have hh := transfer (fun x => x^2) Real.sqrt squareDensity
      (Ioo 0 1) measurableSet_Ioo (by fun_prop)
      (fun y h => Real.hasDerivAt_sqrt h.1.ne')
      (by rintro x ⟨a,b⟩; exact ⟨⟨by positivity,by nlinarith⟩,Real.sqrt_sq a.le⟩)
      (by rintro y ⟨a,b⟩; exact ⟨⟨Real.sqrt_pos.mpr a,by simpa using Real.sqrt_lt_sqrt a.le b⟩,
        Real.sq_sqrt a.le⟩)
    have pos (x : ℝ) : 0 ≤ squareDensity x := by unfold squareDensity; positivity
    simpa only [abs_of_nonneg (pos _)] using hh
  · intro x hx
    unfold squareDensity
    exact (continuousAt_const.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
      (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.mpr hx.1).ne')).continuousWithinAt
  · norm_num [affineDensity,squareDensity,Real.sqrt_div]

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Density
