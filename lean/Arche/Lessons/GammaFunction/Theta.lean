import Mathlib
namespace Arche.Lessons.GammaFunction.Theta
open MeasureTheory Real Filter Topology FourierTransform
noncomputable section

def g (t x : ℝ) := exp (-(π*t)*x^2)
def G (t y : ℝ) := ∫ x : ℝ, g t x * cos (2*π*x*y)
def theta (t : ℝ) := ∑' n : ℤ, g t n

variable {t : ℝ}

lemma gaussInt (ht : 0 < t) : Integrable (g t) :=
  integrable_exp_neg_mul_sq (mul_pos pi_pos ht)

lemma cosineInt (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => g t x * cos (2*π*x*y)) :=
  (gaussInt ht).mul_bdd (by fun_prop) (Eventually.of_forall fun _ => abs_cos_le_one _)

set_option maxHeartbeats 600000 in
lemma parity (ht : 0 < t) (y : ℝ) :
    𝓕 (fun x => (g t x : ℂ)) y = (G t y : ℂ) := by
  let S := fun x => g t x * sin (2*π*x*y)
  have si : Integrable S :=
    (gaussInt ht).mul_bdd (by fun_prop) (Eventually.of_forall fun _ => abs_sin_le_one _)
  have z : (∫ x, S x) = 0 := by
    have e : (fun x => S (-x)) = fun x => -S x := by
      ext x
      simp [S, g, mul_neg, neg_mul]
    have h := integral_neg_eq_self S (μ := volume)
    rw [e, integral_neg] at h
    linarith
  rw [Real.fourier_eq']
  let C := fun x => g t x * cos (2*π*x*y)
  have eq (x : ℝ) :
      Complex.exp (↑(-2 * π * inner ℝ x y) * Complex.I) • (g t x : ℂ) =
        (C x : ℂ) - (S x : ℂ) * Complex.I := by
    rw [show inner ℝ x y = y*x by simp [RCLike.inner_apply], show -2*π*(y*x) = -(2*π*x*y) by ring, Complex.exp_mul_I]
    simp only [C, S, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [eq]
  have ci : Integrable C := cosineInt ht y
  erw [integral_sub ci.ofReal (si.ofReal.mul_const Complex.I),
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, z, Complex.ofReal_zero,
    zero_mul, sub_zero]
  rfl

def D (t y x : ℝ) := -2*π * (x * g t x) * sin (2*π*x*y)

lemma under (ht : 0 < t) (y : ℝ) :
    HasDerivAt (G t) (∫ x, D t y x) y := by
  have hi : Integrable (fun x => x * g t x) :=
    integrable_mul_exp_neg_mul_sq (mul_pos pi_pos ht)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => g t x * cos (2*π*x*u)) (F' := D t)
    (s := Set.univ) univ_mem (Eventually.of_forall fun u => (cosineInt ht u).1)
    (cosineInt ht y) (by unfold D g; fun_prop) ?_
    ((hi.const_mul (-2*π)).norm) ?_).2
  · filter_upwards with x u _
    unfold D
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  · filter_upwards with x u _
    convert! (((hasDerivAt_id' u).const_mul (2*π*x)).cos.const_mul (g t x)) using 1
    unfold D
    ring

lemma ode (ht : 0 < t) (y : ℝ) :
    HasDerivAt (G t) (-2*π*y/t * G t y) y := by
  let v := fun x => sin (2*π*x*y)
  let u' := fun x => t * (-2*π * (x * g t x))
  let v' := fun x => (2*π*y) * cos (2*π*x*y)
  have du (x : ℝ) : HasDerivAt (g t) (u' x) x := by
    convert! (((hasDerivAt_pow 2 x).const_mul (-(π*t))).exp) using 1
    simp [u', g]; ring
  have dv (x : ℝ) : HasDerivAt v (v' x) x := by
    convert! ((((hasDerivAt_id' x).const_mul (2*π)).mul_const y).sin) using 1
    unfold v'; ring
  have he (x : ℝ) : g t x * v' x = (2*π*y) * (g t x * cos (2*π*x*y)) := by
    unfold v'; ring
  have hi : Integrable (g t * v') :=
    ((cosineInt ht y).const_mul (2*π*y)).congr (Eventually.of_forall fun x => (he x).symm)
  have hi' : Integrable (u' * v) :=
    (((integrable_mul_exp_neg_mul_sq (mul_pos pi_pos ht)).const_mul (-2*π)).const_mul t).mul_bdd
      (by unfold v; fun_prop) (Eventually.of_forall fun _ => abs_sin_le_one _)
  have hv : Integrable (g t * v) :=
    (gaussInt ht).mul_bdd (by unfold v; fun_prop) (Eventually.of_forall fun _ => abs_sin_le_one _)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => du x) (fun x _ => dv x) hi hi' hv
  have hu (x : ℝ) : u' x * v x = t * D t y x := by unfold u' v D; ring
  simp_rw [he, hu, integral_const_mul] at h
  convert under ht y using 1
  unfold G
  rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt ht)]
  linarith

lemma transform (ht : 0 < t) (y : ℝ) :
    𝓕 (fun x => (g t x : ℂ)) y = ↑(1/√t * g (1/t) y) := by
  rw [parity ht]
  apply congrArg Complex.ofReal
  let P := fun u => G t u * exp (π*u^2/t)
  have d (u : ℝ) : HasDerivAt P 0 u := by
    convert! (ode ht u).mul ((((hasDerivAt_pow 2 u).const_mul π).div_const t).exp) using 1
    push_cast
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) y 0
  have h0 : G t 0 = 1/√t := by
    simp only [G, g, mul_zero, cos_zero, mul_one, integral_gaussian]
    rw [show π/(π*t) = 1/t by field_simp, sqrt_div zero_le_one, sqrt_one]
  simp only [P, h0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, exp_zero, mul_one] at he
  rw [g, show -(π*(1/t))*y^2 = -(π*y^2/t) by ring, exp_neg, ← div_eq_mul_inv,
    eq_div_iff (exp_pos _).ne']
  exact he

open Asymptotics
lemma decay (ht : 0 < t) :
    (fun x => (g t x : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  simpa only [g, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    using (isLittleO_exp_neg_mul_sq_cocompact
      (show 0 < ((π:ℂ)*t).re by simp; positivity) (-2)).isBigO

open TopologicalSpace ContinuousMap Set

def bellMap (t : ℝ) : C(ℝ, ℝ) := ⟨g t, by unfold g; fun_prop⟩
def slopeMap (t : ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => -2*π*t*(x*g t x), by unfold g; fun_prop⟩

lemma slopeDecay (ht : 0 < t) :
    (slopeMap t : ℝ → ℝ) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  have h : (fun x => x*g t x) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    have htend := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (mul_pos pi_pos ht) 3
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with x hx
    rw [one_mul]
    by_cases h0 : x = 0
    · simp [h0]
    change |x|^(3:ℝ)*g t x < 1 at hx
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hx
    have hg : 0 < g t x := exp_pos _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hg.le, Real.rpow_neg (abs_nonneg _),
      Real.rpow_two, Real.norm_of_nonneg (by positivity), ← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [hx]
  exact h.const_mul_left _

lemma uniform (f : C(ℝ, ℝ)) (hf : (f : ℝ → ℝ) =O[cocompact ℝ]
    (fun x : ℝ => |x| ^ (-(2:ℝ)))) (K : Compacts ℝ) :
    Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact f two_pos hf K).comp_tendsto Int.tendsto_coe_cofinite)

def period (t x : ℝ) := ∑' n : ℤ, g t (x+n)

lemma regular (ht : 0 < t) : ContDiff ℝ 1 (period t) := by
  have hd := uniform _ (slopeDecay ht)
  have hg : (bellMap t : ℝ → ℝ) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    apply IsBigO.of_norm_left
    simpa only [Complex.norm_real, bellMap, ContinuousMap.coe_mk] using (decay ht).norm_left
  have hs : Summable (fun n : ℤ => (bellMap t).comp (ContinuousMap.addRight n)) :=
    summable_of_locally_summable_norm (uniform _ hg)
  let A (n : ℤ) := (slopeMap t).comp (ContinuousMap.addRight n)
  have ha : Summable A := summable_of_locally_summable_norm hd
  have hp (x : ℝ) : HasDerivAt (period t) ((∑' n, A n) x) x := by
    rw [← ContinuousMap.tsum_apply ha]
    let K : Compacts ℝ := ⟨Icc (x-1) (x+1), isCompact_Icc⟩
    have hx : x ∈ Ioo (x-1) (x+1) := ⟨by linarith, by linarith⟩
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n : ℤ => fun y => g t (y+n))
      (g' := fun n y => A n y) (hd K) isOpen_Ioo isPreconnected_Ioo ?_ ?_ hx
      (hasSum_apply hs.hasSum x).summable hx
    · intro n y _
      convert! ((((hasDerivAt_pow 2 (y+n)).const_mul (-(π*t))).exp).comp y
        ((hasDerivAt_id' y).add_const (n:ℝ))) using 1
      simp [A, slopeMap, g]
      ring
    · intro n y hy
      exact ContinuousMap.norm_coe_le_norm ((A n).restrict K) ⟨y, Ioo_subset_Icc_self hy⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (hp x).differentiableAt,
    (show deriv (period t) = (∑' n, A n) from funext (fun x => (hp x).deriv)).symm ▸
      (∑' n, A n).continuous⟩

/-- ana.gamma.theta.proof. Gaussian transform by its ODE and Fourier inversion
of the continuously differentiable periodization at zero. -/
theorem inversion (ht : 0 < t) : theta t = 1/√t * theta (1/t) := by
  let f : C(ℝ, ℂ) := ⟨fun x => g t x, by unfold g; fun_prop⟩
  have unif : ∀ K : Compacts ℝ, Summable fun n : ℤ =>
      ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ := fun K =>
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((isBigO_norm_restrict_cocompact f two_pos (decay ht) K).comp_tendsto Int.tendsto_coe_cofinite)
  have he (x : ℝ) : (∑' n : ℤ, f (x+n)) = (period t x : ℂ) := by
    simp [f, period, Complex.ofReal_tsum]
  let F : C(UnitAddCircle, ℂ) := ⟨(f.periodic_tsum_comp_add_zsmul 1).lift,
    continuous_coinduced_dom.mpr (by
      have hh : (∑' n : ℤ, f.comp (ContinuousMap.addRight n) : C(ℝ,ℂ)) =
          ⟨fun x => period t x, Complex.continuous_ofReal.comp (regular ht).continuous⟩ := by
        ext x
        rw [← ContinuousMap.tsum_apply (summable_of_locally_summable_norm unif)]
        exact he x
      change Continuous (fun x => (∑' n : ℤ, f.comp (ContinuousMap.addRight (n • (1:ℝ)))) x)
      simp only [zsmul_one, hh]
      exact map_continuous _)⟩
  have hc (n : ℤ) : AddCircle.fourierCoeff F n = ↑(1/√t * g (1/t) n) :=
    (Real.fourierCoeff_tsum_comp_add unif n).trans (transform ht n)
  have sum : Summable (AddCircle.fourierCoeff F) := by
    simp_rw [funext hc, Complex.ofReal_mul]
    exact Summable.mul_left _ (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((decay (show 0 < 1/t by positivity)).comp_tendsto Int.tendsto_coe_cofinite))
  have hz := (AddCircle.hasSum_fourier_series_apply_of_summable sum (0:UnitAddCircle)).tsum_eq
  have atZero : F 0 = (theta t : ℂ) := by
    simp only [F, ContinuousMap.coe_mk, ← QuotientAddGroup.mk_zero, Function.Periodic.lift_coe,
      zsmul_one, ← ContinuousMap.tsum_apply (summable_of_locally_summable_norm unif)]
    simpa [period, theta] using he 0
  apply Complex.ofReal_injective
  simpa only [hc, AddCircle.fourier_eval_zero, smul_eq_mul, mul_one, atZero,
    Complex.ofReal_tsum, Complex.ofReal_mul, tsum_mul_left, theta] using hz.symm

end
end Arche.Lessons.GammaFunction.Theta
