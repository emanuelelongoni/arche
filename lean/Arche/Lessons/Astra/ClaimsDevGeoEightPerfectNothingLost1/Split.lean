import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Split
noncomputable section

open Shared MeasureTheory
open scoped FourierTransform ComplexConjugate RealInnerProductSpace
variable {n : ℕ}

lemma continuousFT (g : E n → ℂ) (h : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

lemma realFT (f : E n → ℝ) (hr : Radial f) (y : E n) : (𝓕 (lift f) y).im = 0 := by
  have inv : 𝓕⁻ (lift f) = 𝓕 (lift f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext x
    simp [lift, hr (-x) x (norm_neg x)]
  have eq : conj (𝓕 (lift f) y) = 𝓕⁻ (lift f) y := by
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq', Real.fourier_eq', ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    norm_num [smul_eq_mul, lift, ← Complex.exp_conj, inner_neg_right, map_ofNat]
  rw [inv] at eq
  exact Complex.conj_eq_iff_im.mp eq

lemma linear (f g : E n → ℂ) (u v : ℂ) (hf : Integrable f) (hg : Integrable g) :
    𝓕 (u • f + v • g) = u • 𝓕 f + v • 𝓕 g := by
  have h := VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    (by exact continuous_inner : Continuous fun p : E n × E n => innerₗ (E n) p.1 p.2)
    (hf.smul u) (hg.smul v)
  rw [VectorFourier.fourierIntegral_const_smul, VectorFourier.fourierIntegral_const_smul] at h
  exact h

theorem certificate (f : E n → ℝ) (hc : Continuous f) (hr : Radial f)
    (C : ℝ) (hd : Decay C (lift f)) (ht : Decay C (𝓕 (lift f))) :
    let g := lift f
    let a := fun x => (g x + 𝓕 g x) / 2
    let b := fun x => (g x - 𝓕 g x) / 2
    (∀ y, (𝓕 g y).im = 0) ∧ 𝓕 (𝓕 g) = g ∧ 𝓕 a = a ∧ 𝓕 b = -b ∧
      g = a + b ∧ 𝓕 g = a - b := by
  intro g a b
  have cg : Continuous g := by unfold g lift; fun_prop
  have ig := hd.integrable cg
  have it := ht.integrable (continuousFT g ig)
  have inv : 𝓕 (𝓕 g) = g := by
    funext x
    have e := ig.fourierInv_fourier_eq it (cg.continuousAt (x := -x))
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at e
    exact e.trans (congrArg Complex.ofReal (hr _ _ (norm_neg x)))
  refine ⟨realFT f hr, inv, ?_, ?_, ?_, ?_⟩
  · have eq : a = (1/2 : ℂ) • g + (1/2 : ℂ) • 𝓕 g := by
      funext x; simp [a]; ring
    rw [eq, linear _ _ _ _ ig it, inv, add_comm]
  · have eq : b = (1/2 : ℂ) • g + (-1/2 : ℂ) • 𝓕 g := by
      funext x; simp [b]; ring
    rw [eq, linear _ _ _ _ ig it, inv]
    funext x; simp; ring
  · funext x; simp [a,b]; ring
  · funext x; simp [a,b]; ring

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Split
