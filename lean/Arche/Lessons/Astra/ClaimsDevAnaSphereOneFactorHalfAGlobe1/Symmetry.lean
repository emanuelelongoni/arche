import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Caps

/-! Interchange the center and the sampled point in the unnormalized cap integral. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Symmetry

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared


lemma flip (f g : S → ℂ) (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    (∫ x, (∫ y in cap x c, f y ∂σ) * g x ∂σ) =
      (∫ y, f y * (∫ x in cap y c, g x ∂σ) ∂σ) := by
  let W := {p : S × S | c ≤ height p.1 p.2}
  let H := W.indicator (fun p : S × S => f p.2 * g p.1)
  have hm : MeasurableSet W := measurableSet_le measurable_const
    (by unfold height; fun_prop : Continuous (fun p : S × S => height p.1 p.2)).measurable
  have hc : Continuous (fun p : S × S => f p.2 * g p.1) := by fun_prop
  have hi : Integrable H (σ.prod σ) :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hm
  have left (x : S) : (∫ y, H (x,y) ∂σ) = (∫ y in cap x c, f y ∂σ) * g x := by
    rw [← integral_mul_const, ← integral_indicator (measurable_cap x c)]
    rfl
  have right (y : S) : (∫ x, H (x,y) ∂σ) = f y * (∫ x in cap y c, g x ∂σ) := by
    rw [← integral_const_mul, ← integral_indicator (measurable_cap y c)]
    apply integral_congr_ae
    filter_upwards with x
    have eq : (x,y) ∈ W ↔ x ∈ cap y c := by
      change c ≤ height x y ↔ c ≤ height y x
      rw [Shared.symm x y]
    unfold H
    by_cases h : x ∈ cap y c
    · rw [indicator_of_mem (eq.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt eq.mp h), indicator_of_notMem h]
  have he := (integral_prod H hi).symm.trans (integral_prod_symm H hi)
  simp_rw [left, right] at he
  exact he

lemma vanish {f : S → ℂ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) (hd : c < 1)
    (h : ∀ a, (∫ x in cap a c, f x ∂σ) = 0)
    (hn : ∀ l, Shared.factor l c ≠ 0) : ∀ a, f a = 0 := by
  have hm : -1 < c := by linarith
  intro a
  apply Surface.recover hf a
  intro d _ _
  apply Moments.caps hf a _ d
  intro l
  let K := ((2 * Real.pi * (1-c) : ℝ) : ℂ)
  have hk : K ≠ 0 := by
    unfold K
    exact_mod_cast (mul_pos (by positivity : 0 < 2 * Real.pi) (sub_pos.mpr hd)).ne'
  let u := zonal l a
  have hu (y : S) : (∫ x in cap y c, u x ∂σ) = u y * ((Shared.factor l c : ℂ) * K) := by
    have e := Caps.eigen_mean (Zonal.eigen l a) hm hd y
    unfold avg at e
    rw [Surface.area y hm.le hd.le] at e
    change (∫ x in cap y c, u x ∂σ) / K = (Shared.factor l c : ℂ) * u y at e
    rw [(div_eq_iff hk).mp e]
    ring
  have he := flip f u hf (Zonal.eigen l a).cont c
  simp_rw [h, hu, zero_mul, integral_zero, ← mul_assoc (f _) (u _), integral_mul_const] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (hn l)) hk)

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Symmetry
