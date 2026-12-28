import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Mean
noncomputable section

open MeasureTheory Shared
open scoped FourierTransform RealInnerProductSpace
variable {n : ℕ}

lemma radial (f : E n → ℝ) (hr : Radial f) : Radial (𝓕 (lift f)) := by
  intro x y hxy
  let g := (ℝ ∙ (x - y))ᗮ.reflection
  have he : lift f ∘ g = lift f := by
    funext z
    exact congrArg Complex.ofReal (hr (g z) z (g.norm_map z))
  have hg : g x = y := Submodule.reflection_sub hxy
  simpa only [he, hg] using Real.fourier_comp_linearIsometry g (lift f) x

/-- All orthogonal maps, including reflections. -/
abbrev O (n : ℕ) := unitary (E n →L[ℝ] E n)

local instance : IsTopologicalGroup (O n) :=
  have : ContinuousStar (E n →L[ℝ] E n) :=
    ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E n) (F := E n)).continuous⟩
  inferInstance

local instance : MeasurableSpace (O n) := borel (O n)
local instance : BorelSpace (O n) := ⟨rfl⟩

/-- Normalized right Haar measure, obtained by inverting left Haar measure. -/
def μ (n : ℕ) : Measure (O n) := (Measure.haarMeasure ⊤).inv

instance : IsProbabilityMeasure (μ n) := by
  constructor
  rw [μ, Measure.inv_apply, Set.inv_univ]
  exact Measure.haarMeasure_self (K₀ := ⊤)

instance : (μ n).IsMulRightInvariant := by unfold μ; infer_instance

def iso (g : O n) : E n ≃ₗᵢ[ℝ] E n := Unitary.linearIsometryEquiv g

def average {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E n → V) (x : E n) : V := ∫ g, f (iso g x) ∂μ n

lemma radial_average (f : E n → ℝ) : Radial (average f) := by
  intro x y hxy
  let g : O n := Unitary.linearIsometryEquiv.symm (ℝ ∙ (x - y))ᗮ.reflection
  have hg : iso g x = y := Submodule.reflection_sub hxy
  rw [← hg]
  exact (integral_mul_right_eq_self (μ := μ n) (fun k : O n => f (iso k x)) g).symm

lemma continuous_average {f : E n → ℝ} (hf : Continuous f) : Continuous (average f) := by
  have ha : Continuous (fun p : E n × O n => iso p.2 p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  unfold average
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ n)
      (f := fun x g => f (iso g x)) (hf.comp ha) isCompact_univ)

lemma decay_average {f : E n → ℂ} {C : ℝ} (hd : Decay C f) : Decay C (average f) := by
  intro x
  have h : ∀ g : O n, ‖f (iso g x)‖ ≤ C * (1 + ‖x‖) ^ (-(n + 1 : ℝ)) := by
    intro g
    simpa only [LinearIsometryEquiv.norm_map] using hd (iso g x)
  simpa [average] using norm_integral_le_of_norm_le_const (ae_of_all (μ n) h)

lemma lift_average (f : E n → ℝ) : lift (average f) = average (lift f) := by
  funext x
  exact integral_complex_ofReal.symm

lemma fourier_average {f : E n → ℂ} {C : ℝ} (hf : Continuous f) (hd : Decay C f) :
    𝓕 (average f) = average (𝓕 f) := by
  funext y
  let K (g : O n) (x : E n) := 𝐞 (-⟪x, y⟫) • f (iso g x)
  have hc : Continuous K.uncurry := by
    have ha : Continuous (fun p : O n × E n => iso p.1 p.2) :=
      (continuous_subtypeVal.comp continuous_fst).clm_apply continuous_snd
    exact (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const).neg).smul
      (hf.comp ha)
  have hi : Integrable K.uncurry ((μ n).prod volume) := by
    refine (((integrable_one_add_norm (E := E n) (μ := volume) (r := (n : ℝ)+1)
      (by simp [E])).const_mul C).comp_snd (μ n)).mono' hc.aestronglyMeasurable ?_
    refine ae_of_all _ fun ⟨g, x⟩ => ?_
    change ‖𝐞 (-⟪x, y⟫) • f (iso g x)‖ ≤ C * (1 + ‖x‖) ^ (-(n + 1 : ℝ))
    simpa [Circle.smul_def] using hd (iso g x)
  calc
    𝓕 (average f) y = ∫ x, ∫ g, K g x ∂μ n := by
      simp only [Real.fourier_eq, average, K, Circle.smul_def, integral_smul]
    _ = ∫ g, ∫ x, K g x ∂volume ∂μ n := (integral_integral_swap (f := K) hi).symm
    _ = average (𝓕 f) y := by
      exact integral_congr_ae (ae_of_all _ fun g =>
        Real.fourier_comp_linearIsometry (iso g) f y)

/-- Averaging over the full orthogonal group preserves the linear-programming
constraints and both values at zero, with the original decay constant. -/
theorem mean {C : ℝ} (f : E n → ℝ) (hf : Continuous f)
    (hd : Decay C (lift f)) (hD : Decay C (𝓕 (lift f)))
    (hr : ∀ y, (𝓕 (lift f) y).im = 0) :
    Continuous (average f) ∧ Radial (average f) ∧
    Decay C (lift (average f)) ∧ Decay C (𝓕 (lift (average f))) ∧
    𝓕 (lift (average f)) = average (𝓕 (lift f)) ∧
    (∀ y, (𝓕 (lift (average f)) y).im = 0) ∧
    average f 0 = f 0 ∧ 𝓕 (lift (average f)) 0 = 𝓕 (lift f) 0 ∧
    (∀ r : ℝ, (∀ x, r ≤ ‖x‖ → f x ≤ 0) → ∀ x, r ≤ ‖x‖ → average f x ≤ 0) ∧
    ((∀ y, 0 ≤ (𝓕 (lift f) y).re) → ∀ y, 0 ≤ (𝓕 (lift (average f)) y).re) := by
  rw [lift_average, fourier_average (f := lift f) (Complex.continuous_ofReal.comp hf) hd]
  let F (y : E n) := (𝓕 (lift f) y).re
  have he : average (𝓕 (lift f)) = lift (average F) := by
    rw [lift_average]
    congr 1
    funext y
    exact Complex.ext rfl (hr y)
  refine ⟨continuous_average hf, radial_average f, decay_average hd, decay_average hD,
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact fun _ => rfl
  · simp [average]
  · simp [average]
  · intro r hs x hx
    exact integral_nonpos fun g => hs (iso g x) (by simpa using hx)
  · rw [he]
    intro hs y
    change 0 ≤ average F y
    exact integral_nonneg fun g => hs (iso g y)

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Mean
