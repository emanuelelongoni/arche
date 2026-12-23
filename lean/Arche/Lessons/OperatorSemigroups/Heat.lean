import Arche.Lessons.OperatorSemigroups.StepMean
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The heat semigroup on the bounded uniformly continuous functions, as the mean over a Gaussian
distance. -/

namespace Arche.Lessons.OperatorSemigroups.Heat

open Filter Topology MeasureTheory ProbabilityTheory Basic StepMean
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The heat kernel `K_t(x) = (4πt)^{-n/2} e^{-|x|²/(4t)}`. -/
noncomputable def kernel (t : ℝ) (x : E) : ℝ :=
  (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The density of the standard Gaussian distribution. -/
noncomputable def rho (z : E) : ℝ :=
  (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-(1 / 2) * ‖z‖ ^ 2)

lemma rho_nonneg (z : E) : 0 ≤ rho z := by unfold rho; positivity

lemma rho_integrable : Integrable (rho : E → ℝ) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) 0 0).re.const_mul ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun z => ?_)
  unfold rho
  dsimp only
  congr 1
  have : (-(1 / 2 : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * ((⟪(0 : E), z⟫ : ℝ) : ℂ)) =
      ((-(1 / 2) * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_exp]
  rfl

/-- The coordinates of `Z` are independent standard Gaussian variables: `Z` has the density
`(2π)^{-n/2} e^{-|z|²/2}`. Both sides have the characteristic function `e^{-|ξ|²/2}`. -/
lemma gauss_density :
    stdGaussian E = (volume : Measure E).withDensity fun z => ENNReal.ofReal (rho z) := by
  have : IsFiniteMeasure ((volume : Measure E).withDensity fun z => ENNReal.ofReal (rho z)) :=
    isFiniteMeasure_withDensity_ofReal rho_integrable.2
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by unfold rho; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I ξ
  have e : ∀ z : E, (ENNReal.ofReal (rho z)).toReal • Complex.exp (⟪z, ξ⟫ * Complex.I) =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * ‖z‖ ^ 2 + Complex.I * ⟪ξ, z⟫) := by
    intro z
    rw [ENNReal.toReal_ofReal (rho_nonneg z), Complex.real_smul, rho, Complex.exp_add,
      Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, real_inner_comm z ξ]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, h, ← mul_assoc]
  have c : (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (Real.pi / (1 / 2 : ℂ)) ^ (Module.finrank ℝ E / 2 : ℂ) = 1 := by
    have q : (Real.pi / (1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    have q' : (Module.finrank ℝ E / 2 : ℂ) = (((Module.finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [q, q', ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity)]
    simp [neg_div]
  rw [c, one_mul]
  congr 1
  rw [mul_comm]
  simp
  ring

variable (E) in
/-- `(T(t) f)(x) = E f(x + √(2t) Z)`; for `t = 0` this is `f(x)`. -/
noncomputable def heatOp (t : ℝ) : BUC E →L[ℝ] BUC E := step (stdGaussian E) √(2 * t)

/-- The substitution `y = x + √(2t) z`: the mean is the integral against the heat kernel. -/
theorem heatOp_kernel {t : ℝ} (ht : 0 < t) (f : BUC E) (x : E) :
    heatOp E t f x = ∫ y, kernel t (x - y) * f y := by
  have hr : 0 < √(2 * t) := by positivity
  have r2 : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have h1 : heatOp E t f x = ∫ z, rho z * f (x + √(2 * t) • z) := by
    rw [heatOp, step_apply, gauss_density, integral_withDensity_eq_integral_toReal_smul
      (by unfold rho; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (rho_nonneg z)]
  have h2 : (∫ y, kernel t (x - y) * f y) = ∫ w, kernel t w * f (x + w) := by
    rw [← integral_add_left_eq_self _ x]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [kernel, sub_add_cancel_left, norm_neg]
  have h3 := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun w => kernel t w * f (x + w)) √(2 * t) (hR := hr.le)
  have p : √(2 * t) ^ Module.finrank ℝ E ≠ 0 := by positivity
  have h4 : (∫ w, kernel t w * f (x + w)) = √(2 * t) ^ Module.finrank ℝ E *
      ∫ z, kernel t (√(2 * t) • z) * f (x + √(2 * t) • z) := by
    rw [h3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ p, one_mul]
  rw [h1, h2, h4, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  unfold rho kernel
  have a : √(2 * t) ^ Module.finrank ℝ E = (2 * t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have b : (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (2 * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  have c : (2 * t) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      (2 * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp [neg_div]
  have d : -‖√(2 * t) • z‖ ^ 2 / (4 * t) = -(1 / 2) * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, r2]; field_simp; ring
  rw [a, b, d, ← mul_assoc, ← mul_assoc, c, one_mul]

/-- `√(2s) Z + √(2t) Z'` has the same distribution as `√(2(s+t)) Z`. -/
lemma gauss_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((stdGaussian E).map (√(2 * s) • ·)) ∗ ((stdGaussian E).map (√(2 * t) • ·)) =
      (stdGaussian E).map (√(2 * (s + t)) • ·) := by
  have p (r : ℝ) : IsProbabilityMeasure ((stdGaussian E).map (r • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have := p √(2 * s)
  have := p √(2 * t)
  have := p √(2 * (s + t))
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_conv, charFun_map_smul, charFun_map_smul, charFun_map_smul, charFun_stdGaussian,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have q (r : ℝ) (hr : 0 ≤ r) : ((‖√(2 * r) • ξ‖ : ℝ) : ℂ) ^ 2 = ((2 * r * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Complex.ofReal_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
  rw [q s hs, q t ht, q (s + t) (add_nonneg hs ht)]
  push_cast
  ring

lemma heatOp_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : BUC E) :
    heatOp E (s + t) f = heatOp E s (heatOp E t f) := by
  have p (r : ℝ) : IsProbabilityMeasure ((stdGaussian E).map (r • ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have := p √(2 * s)
  have := p √(2 * t)
  refine DFunLike.ext _ _ fun x => ?_
  have c : Continuous fun w => f (x + w) := by fun_prop
  have h : heatOp E (s + t) f x =
      ∫ w, f (x + w) ∂((stdGaussian E).map (√(2 * (s + t)) • ·)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]; rfl
  rw [h, ← gauss_add hs ht, integral_conv, integral_map (by fun_prop)]
  · rw [heatOp, step_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [integral_map (by fun_prop) (by fun_prop), heatOp, step_apply]
    simp only [add_assoc]
  · refine (Continuous.aestronglyMeasurable ?_)
    have := (cont (step ((stdGaussian E).map (√(2 * t) • ·)) 1 f)).comp (continuous_const_add x)
    simpa [Function.comp_def, step_apply, add_assoc] using this
  · exact Integrable.of_bound (by fun_prop) ‖f‖ (Eventually.of_forall fun z => le_norm f _)

variable (E) in
/-- Part (a): the heat semigroup. -/
noncomputable def heat : ContractionSemigroup ℝ (BUC E) where
  T := heatOp E
  zero := by rw [heatOp, mul_zero, Real.sqrt_zero, step_zero]
  add hs ht f := heatOp_add hs ht f
  contr _ f := by simpa using (heatOp E _).le_of_opNorm_le (step_norm (stdGaussian E) _) f
  cont f := by
    refine (step_cont (stdGaussian E) f).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun t : ℝ => √(2 * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      exact Set.mem_Ioi.2 (by positivity)

/-! ### Taylor's formula from partial derivatives -/

/-- The derivative along a line. -/
lemma line {g g' : E → ℝ} {v : E} (h : ∀ y, HasLineDerivAt ℝ g (g' y) y v) (x : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => g (x + r • v)) (g' (x + s • v)) s := by
  have h1 : HasDerivAt (fun r : ℝ => g (x + s • v + r • v)) (g' (x + s • v)) (s - s) := by
    rw [sub_self]; exact h (x + s • v)
  have h2 := h1.comp_sub_const s s
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [add_assoc, ← add_smul]; congr 3; ring

variable {ι : Type*} [Fintype ι]

lemma total (e : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (h : E) :
    (∑ i, c i • innerSL ℝ (e i)) h = ∑ i, ⟪e i, h⟫ * c i := by
  change ContinuousLinearMap.apply ℝ ℝ h (∑ i, c i • innerSL ℝ (e i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A function with continuous partial derivatives is differentiable. -/
lemma differentiable (e : OrthonormalBasis ι ℝ E) {g : E → ℝ} {p : ι → E → ℝ}
    (hc : ∀ i, Continuous (p i)) (hl : ∀ i y, HasLineDerivAt ℝ g (p i y) y (e i)) (x : E) :
    HasFDerivAt g (∑ i, p i x • innerSL ℝ (e i)) x := by
  classical
  have claim (S : Finset ι) : (fun h => g (x + ∑ i ∈ S, ⟪e i, h⟫ • e i) - g x -
      ∑ i ∈ S, ⟪e i, h⟫ * p i x) =o[𝓝 0] fun h : E => h := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      let P (h : E) : E := ∑ i ∈ S, ⟪e i, h⟫ • e i
      have key : (fun h => g (x + P h + ⟪e j, h⟫ • e j) - g (x + P h) - ⟪e j, h⟫ * p j x)
          =o[𝓝 0] fun h : E => h := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 ((hc j).continuousAt (x := x)) ε hε
        have l : Tendsto (fun h : E => ‖P h‖ + ‖h‖) (𝓝 0) (𝓝 0) := by
          have : Continuous fun h : E => ‖P h‖ + ‖h‖ := by fun_prop
          simpa [P] using this.tendsto 0
        filter_upwards [l.eventually_lt_const hδ] with h hh
        have c1 : |⟪e j, h⟫| ≤ ‖h‖ := by
          simpa using abs_real_inner_le_norm (e j) h
        have mv := (convex_uIcc 0 ⟪e j, h⟫).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s : ℝ => g (x + P h + s • e j) - s * p j x)
          (f' := fun s : ℝ => p j (x + P h + s • e j) - 1 * p j x) (C := ε)
          (fun s _ => ((line (hl j) (x + P h) s).sub
            ((hasDerivAt_id s).mul_const (p j x))).hasDerivWithinAt)
          (fun s hs => by
            have hs' : |s| ≤ ‖h‖ := by
              have := Set.abs_sub_left_of_mem_uIcc hs
              rw [sub_zero, sub_zero] at this
              exact this.trans c1
            have : dist (x + P h + s • e j) x < δ := by
              rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
              refine (norm_add_le _ _).trans_lt ?_
              rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs]
              linarith
            rw [one_mul]
            exact (hd this).le)
          Set.left_mem_uIcc Set.right_mem_uIcc
        rw [zero_smul, add_zero, zero_mul, sub_zero, sub_zero, Real.norm_eq_abs ⟪e j, h⟫] at mv
        calc _ = ‖g (x + P h + ⟪e j, h⟫ • e j) - ⟪e j, h⟫ * p j x - g (x + P h)‖ := by
              congr 1; ring
          _ ≤ _ := mv.trans (mul_le_mul_of_nonneg_left c1 hε.le)
      refine (key.add ih).congr_left fun h => ?_
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have : x + (⟪e j, h⟫ • e j + ∑ i ∈ S, ⟪e i, h⟫ • e i) = x + P h + ⟪e j, h⟫ • e j := by
        simp only [P]; abel
      rw [this]
      simp only [P]
      ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (claim Finset.univ).congr_left fun h => ?_
  rw [e.sum_repr' h, total]

/-- Taylor's formula of order two with a bound for the remainder. -/
lemma taylor_two {φ φ₁ φ₂ : ℝ → ℝ} {C : ℝ} (h₁ : ∀ s, HasDerivAt φ (φ₁ s) s)
    (h₂ : ∀ s, HasDerivAt φ₁ (φ₂ s) s) (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ₂ s - φ₂ 0| ≤ C) :
    |φ 1 - φ 0 - φ₁ 0 - φ₂ 0 / 2| ≤ C := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp))
  have a (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖φ₁ s - φ₁ 0 - s * φ₂ 0‖ ≤ C := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => φ₁ s - s * φ₂ 0)
      (f' := fun s => φ₂ s - 1 * φ₂ 0) (C := C) (a := 0) (b := 1)
      (fun s _ => ((h₂ s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt)
      (fun s hs => by rw [one_mul]; exact hC s (Set.Ico_subset_Icc_self hs)) s hs
    rw [zero_mul, sub_zero, sub_zero] at this
    have e : φ₁ s - φ₁ 0 - s * φ₂ 0 = φ₁ s - s * φ₂ 0 - φ₁ 0 := by ring
    rw [e]
    exact this.trans (mul_le_of_le_one_right C0 hs.2)
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => φ s - s * φ₁ 0 - s ^ 2 / 2 * φ₂ 0)
    (f' := fun s => φ₁ s - φ₁ 0 - s * φ₂ 0) (C := C)
    (fun s _ => by
      have d := ((h₁ s).sub ((hasDerivAt_id s).mul_const (φ₁ 0))).sub
        ((((hasDerivAt_id s).pow 2).div_const 2).mul_const (φ₂ 0))
      refine (d.congr_deriv ?_).hasDerivWithinAt
      simp) (fun s hs => a s (Set.Ico_subset_Icc_self hs))
  rw [Real.norm_eq_abs] at this
  refine le_of_eq_of_le ?_ this
  congr 1; ring

/-- The remainder in `f (x + h) = f x + ∑ hᵢ ∂ᵢf x + ½ ∑ hᵢ hⱼ ∂ᵢ∂ⱼf x + r x h` is small of the
second order, uniformly in `x`, as the second derivatives are bounded and uniformly continuous. -/
lemma remainder (e : OrthonormalBasis ι ℝ E) (f : BUC E) (p : ι → BUC E) (q : ι → ι → BUC E)
    (hp : ∀ i x, HasLineDerivAt ℝ f (p i x) x (e i))
    (hq : ∀ i j x, HasLineDerivAt ℝ (p j) (q i j x) x (e i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x h : E, |f (x + h) - f x - (∑ j, ⟪e j, h⟫ * p j x) -
        (∑ j, ⟪e j, h⟫ * ∑ i, ⟪e i, h⟫ * q i j x) / 2| ≤
      ‖h‖ ^ 2 * (ε + (∑ j, ∑ i, 2 * ‖q i j‖) * (if ‖h‖ ≤ δ then 0 else 1)) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hN : 0 < N := by positivity
  have ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j i, ∀ x y : E, ‖y - x‖ ≤ δ → |q i j y - q i j x| ≤ ε / N := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    obtain ⟨δ, hδ, h⟩ := modulus (q i j) (div_pos hε hN)
    filter_upwards [Ioo_mem_nhdsGT hδ] with d hd x y hxy using h x y (hxy.trans hd.2.le)
  obtain ⟨δ, hδ', hδ⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun x h => ?_⟩
  have d1 (s : ℝ) : HasDerivAt (fun s : ℝ => f (x + s • h)) (∑ j, ⟪e j, h⟫ * p j (x + s • h)) s := by
    have := line (g := f) (g' := fun y => ∑ j, ⟪e j, h⟫ * p j y) (v := h) (fun y => by
      have := (differentiable e (fun i => cont (p i)) hp y).hasLineDerivAt h
      refine this.congr_deriv ?_
      exact total e _ h) x s
    exact this
  have d2 (s : ℝ) : HasDerivAt (fun s : ℝ => ∑ j, ⟪e j, h⟫ * p j (x + s • h))
      (∑ j, ⟪e j, h⟫ * ∑ i, ⟪e i, h⟫ * q i j (x + s • h)) s := by
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
    refine line (g := p j) (g' := fun y => ∑ i, ⟪e i, h⟫ * q i j y) (v := h) (fun y => ?_) x s
    have := (differentiable e (fun i => cont (q i j)) (fun i => hq i j) y).hasLineDerivAt h
    refine this.congr_deriv ?_
    exact total e _ h
  have t := taylor_two d1 d2 (C := ‖h‖ ^ 2 * (ε + (∑ j, ∑ i, 2 * ‖q i j‖) *
    (if ‖h‖ ≤ δ then 0 else 1))) fun s hs => ?_
  · simpa using t
  rw [zero_smul, add_zero, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  have c (i : ι) : |⟪e i, h⟫| ≤ ‖h‖ := by simpa using abs_real_inner_le_norm (e i) h
  have b (j i : ι) : |q i j (x + s • h) - q i j x| ≤
      ε / N + 2 * ‖q i j‖ * (if ‖h‖ ≤ δ then 0 else 1) := by
    split_ifs with k
    · rw [mul_zero, add_zero]
      refine hδ' j i x _ ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans k
    · have := abs_sub (q i j (x + s • h)) (q i j x)
      have : 0 < ε / N := by positivity
      linarith [le_norm (q i j) (x + s • h), le_norm (q i j) x]
  calc |∑ j, ⟪e j, h⟫ * ∑ i, ⟪e i, h⟫ * (q i j (x + s • h) - q i j x)|
      ≤ ∑ j, ‖h‖ * ∑ i, ‖h‖ * (ε / N + 2 * ‖q i j‖ * (if ‖h‖ ≤ δ then 0 else 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (c j) ?_ (abs_nonneg _) (norm_nonneg _)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (c i) (b j i) (abs_nonneg _) (norm_nonneg _)
    _ = ‖h‖ ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * (ε / N) + (∑ j, ∑ i, 2 * ‖q i j‖) *
        (if ‖h‖ ≤ δ then 0 else 1)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
        rw [← mul_div_assoc, div_le_iff₀ hN, mul_comm]
        exact mul_le_mul_of_nonneg_left (by simp [N]) hε.le

/-- `E(Zᵢ) = 0`. -/
lemma first_moment (v : E) : ∫ z, ⟪v, z⟫ ∂(stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ v)

/-- `E(Zᵢ Zⱼ) = 0` for `i ≠ j` and `E(Zᵢ²) = 1`. -/
lemma second_moment (v w : E) : ∫ z, ⟪v, z⟫ * ⟪w, z⟫ ∂(stdGaussian E) = ⟪v, w⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id v w
  rw [covarianceBilin_stdGaussian] at h
  simp only [integral_id_stdGaussian, id, sub_zero] at h
  exact h.symm

lemma square_integrable : Integrable (fun z : E => ‖z‖ ^ 2) (stdGaussian E) := by
  simpa using (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (by norm_num)

/-- Part (b) for any orthonormal basis: if `f`, its partial derivatives `p i` and its second
partial derivatives `q i j = ∂ᵢ∂ⱼf` lie in `X`, then `A f = ∑ q i i`. -/
theorem generator_heat (e : OrthonormalBasis ι ℝ E) (f : BUC E) (p : ι → BUC E)
    (q : ι → ι → BUC E) (hp : ∀ i x, HasLineDerivAt ℝ f (p i x) x (e i))
    (hq : ∀ i j x, HasLineDerivAt ℝ (p j) (q i j x) x (e i)) :
    HasGen (heat E) f (∑ i, q i i) := by
  classical
  have i1 (v : E) : Integrable (fun z => ⟪v, z⟫) (stdGaussian E) :=
    (innerSL ℝ v).integrable_comp IsGaussian.integrable_id
  have i2 (v w : E) : Integrable (fun z => ⟪v, z⟫ * ⟪w, z⟫) (stdGaussian E) := by
    refine (square_integrable.const_mul (‖v‖ * ‖w‖)).mono' (by fun_prop)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    calc _ ≤ (‖v‖ * ‖z‖) * (‖w‖ * ‖z‖) :=
          mul_le_mul (norm_inner_le_norm v z) (norm_inner_le_norm w z) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  have i3 (x : E) (j i : ι) : Integrable (fun z => ⟪e j, z⟫ * (⟪e i, z⟫ * q i j x))
      (stdGaussian E) := by
    simpa only [mul_assoc] using (i2 (e j) (e i)).mul_const (q i j x)
  refine first_order (stdGaussian E) f _ (fun x h => ∑ j, ⟪e j, h⟫ * p j x)
    (fun x h => ∑ j, ⟪e j, h⟫ * ∑ i, ⟪e i, h⟫ * q i j x) ?_ ?_ ?_ ?_ ?_ ?_ square_integrable
    (M := ∑ j, ∑ i, 2 * ‖q i j‖) (by positivity) fun ε hε => remainder e f p q hp hq hε
  · intro x r h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; ring
  · intro x r h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i, ⟪e i, r • h⟫ * q i j x = r * ∑ i, ⟪e i, h⟫ * q i j x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; ring
    rw [this, inner_smul_right]; ring
  · exact fun x => integrable_finsetSum _ fun j _ => (i1 _).mul_const _
  · intro x
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => i3 x j i
  · intro x
    rw [integral_finsetSum _ fun j _ => (i1 _).mul_const _]
    simp [integral_mul_const, first_moment]
  · intro x
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => i3 x j i]
    have : ∀ j, ∫ z, ∑ i, ⟪e j, z⟫ * (⟪e i, z⟫ * q i j x) ∂(stdGaussian E) = q j j x := by
      intro j
      rw [integral_finsetSum _ fun i _ => i3 x j i]
      simp only [← mul_assoc, integral_mul_const, second_moment, e.inner_eq_ite]
      simp
    simp only [this]
    exact (sum_apply Finset.univ (fun i => q i i) x).symm

end Gauss

/-- `ana.semigroups.heat.proof`. On `ℝⁿ`, for every `n`: (a) the operators `T(0) = 1` and
`(T(t) f)(x) = ∫ K_t(x - y) f(y) dy` for `t > 0` are a contraction semigroup on the space of the
bounded uniformly continuous functions; (b) if `f`, its partial derivatives `p i = ∂ᵢf` and
`q i j = ∂ᵢ∂ⱼf` are in this space, then `f ∈ D(A)` and `A f = ∑ ∂ᵢ∂ᵢf`. -/
theorem heat_semigroup (n : ℕ) :
    ∃ T : ContractionSemigroup ℝ (BUC (EuclideanSpace ℝ (Fin n))),
      (T.T 0 = 1 ∧ ∀ t : ℝ, 0 < t → ∀ (f : BUC (EuclideanSpace ℝ (Fin n))) x,
        T.T t f x = ∫ y, (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
          Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * f y) ∧
      ∀ (f : BUC (EuclideanSpace ℝ (Fin n))) (p : Fin n → BUC (EuclideanSpace ℝ (Fin n)))
        (q : Fin n → Fin n → BUC (EuclideanSpace ℝ (Fin n))),
        (∀ i x, HasLineDerivAt ℝ f (p i x) x (EuclideanSpace.single i 1)) →
        (∀ i j x, HasLineDerivAt ℝ (p j) (q i j x) x (EuclideanSpace.single i 1)) →
        ∃ h : f ∈ (generator T).domain, ∀ x, generator T ⟨f, h⟩ x = ∑ i, q i i x := by
  refine ⟨heat _, ⟨(heat _).zero, fun t ht f x => ?_⟩, fun f p q hp hq => ?_⟩
  · have := heatOp_kernel ht f x
    simp only [kernel, finrank_euclideanSpace, Fintype.card_fin] at this
    exact this
  · have h := generator_heat (EuclideanSpace.basisFun (Fin n) ℝ) f p q (by simpa using hp)
      (by simpa using hq)
    refine ⟨⟨_, h⟩, fun x => ?_⟩
    rw [(generator_spec (heat _) ⟨f, _, h⟩).unique h]
    exact sum_apply Finset.univ (fun i => q i i) x

end Arche.Lessons.OperatorSemigroups.Heat
