import Arche.Lessons.GaussianVectors.Poincare

/-!
The logarithmic Sobolev inequality for a standard Gaussian vector, by the entropy of the
averages `G_τ` along the path to independence.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped Gradient RealInnerProductSpace ENNReal NNReal

namespace Arche.Lessons.GaussianVectors.LogSobolev

open SharedAnalysis Poincare

variable {n : ℕ}

/-- `y ln y`, with the value `0` at `0`. -/
noncomputable def φ (y : ℝ) : ℝ := y * Real.log y

lemma φc : Continuous φ := Real.continuous_mul_log

lemma φlow {y : ℝ} (hy : 0 ≤ y) : -(rexp 1)⁻¹ ≤ φ y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [φ, (exp_pos 1).le]
  have h := Real.log_le_sub_one_of_pos (x := (rexp 1 * y)⁻¹) (by positivity)
  rw [Real.log_inv, Real.log_mul (exp_pos 1).ne' hy.ne', Real.log_exp] at h
  have h2 : -Real.log y ≤ (rexp 1 * y)⁻¹ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hy.le
  have h4 : y * (rexp 1 * y)⁻¹ = (rexp 1)⁻¹ := by field_simp
  rw [h4] at h3
  unfold φ; linarith

/-- The averages `G_τ(x) = E F(τ x + √(1-τ²) Z')`. -/
noncomputable def G (F : E n → ℝ) (τ : ℝ) (x : E n) : ℝ := ∫ z, F (U τ (x, z)) ∂(gauss n)

/-- The averages `H_τ(x) = E ∇F(τ x + √(1-τ²) Z')`. -/
noncomputable def H (F : E n → ℝ) (τ : ℝ) (x : E n) : E n := ∫ z, ∇ F (U τ (x, z)) ∂(gauss n)

/-- The hypotheses of the first three steps. -/
structure Good (F : E n → ℝ) (a b D : ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  pos : 0 < a
  low : ∀ x, a ≤ F x
  up : ∀ x, F x ≤ b
  grad : ∀ x, ‖∇ F x‖ ≤ D

variable {F : E n → ℝ} {a b D : ℝ}

section
variable (g : Good F a b D)
include g

lemma Good.D0 : 0 ≤ D := (norm_nonneg _).trans (g.grad 0)
lemma Good.abs (x : E n) : |F x| ≤ b := by
  rw [abs_of_nonneg (g.pos.le.trans (g.low x))]; exact g.up x

lemma Good.int (τ : ℝ) (x : E n) : Integrable (fun z => F (U τ (x, z))) (gauss n) :=
  (integrable_const b).mono' (g.smooth.continuous.comp ((contU τ).comp
    (by fun_prop : Continuous fun z : E n => (x, z)))).aestronglyMeasurable
    (ae_of_all _ fun z => g.abs _)

lemma Good.intGrad (τ : ℝ) (x : E n) : Integrable (fun z => ∇ F (U τ (x, z))) (gauss n) :=
  (integrable_const D).mono' ((gradCont g.smooth).comp ((contU τ).comp
    (by fun_prop : Continuous fun z : E n => (x, z)))).aestronglyMeasurable
    (ae_of_all _ fun z => g.grad _)

lemma Good.Glow (τ : ℝ) (x : E n) : a ≤ G F τ x := by
  have := integral_mono (integrable_const a) (g.int τ x) fun z => g.low (U τ (x, z))
  simpa [G] using this

lemma Good.Gup (τ : ℝ) (x : E n) : G F τ x ≤ b := by
  have := integral_mono (g.int τ x) (integrable_const b) fun z => g.up (U τ (x, z))
  simpa [G] using this

lemma Good.Gpos (τ : ℝ) (x : E n) : 0 < G F τ x := g.pos.trans_le (g.Glow τ x)

lemma Good.Hbound (τ : ℝ) (x : E n) : ‖H F τ x‖ ≤ D := by
  have := norm_integral_le_of_norm_le_const (μ := gauss n) (f := fun z => ∇ F (U τ (x, z)))
    (C := D) (ae_of_all _ fun z => g.grad _)
  simpa [H] using this

lemma Good.Hcont (τ : ℝ) : Continuous (H F τ) := by
  refine continuous_of_dominated (bound := fun _ => D) (fun x => (g.intGrad τ x).1)
    (fun x => ae_of_all _ fun z => g.grad _) (integrable_const _) (ae_of_all _ fun z => ?_)
  exact (gradCont g.smooth).comp ((contU τ).comp (by fun_prop : Continuous fun x : E n => (x, z)))

/-- `G_τ` has the gradient `τ H_τ`. -/
lemma Good.Ggrad (τ : ℝ) (x : E n) : HasGradientAt (G F τ) (τ • H F τ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gauss n)
    (univ_mem : univ ∈ 𝓝 x) (F := fun x z => F (U τ (x, z)))
    (F' := fun x z => innerSL ℝ (τ • ∇ F (U τ (x, z)))) (bound := fun _ => |τ| * D)
    (Eventually.of_forall fun x => (g.int τ x).1) (g.int τ x)
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable ((g.intGrad τ x).1.const_smul τ))
    (ae_of_all _ fun z x _ => ?_) (integrable_const _) (ae_of_all _ fun z x _ => ?_)
  · refine key.congr_fderiv ?_
    have e := (innerSL ℝ).integral_comp_comm (φ := fun z => τ • ∇ F (U τ (x, z)))
      ((g.intGrad τ x).smul τ)
    rw [e, integral_smul]
    rfl
  · rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs]
    gcongr; exact g.grad _
  · have h1 : HasFDerivAt (fun x : E n => U τ (x, z)) (τ • ContinuousLinearMap.id ℝ (E n)) x :=
      ((hasFDerivAt_id x).const_smul τ).add_const (√(1-τ^2) • z)
    have h2 := ((g.smooth.differentiable one_ne_zero) (U τ (x, z))).hasFDerivAt.comp x h1
    refine HasFDerivAt.congr_fderiv h2 ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_smul_left,
      inner_gradient_left]
    simp

lemma Good.Gsmooth (τ : ℝ) : ContDiff ℝ 1 (G F τ) := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun x => innerSL ℝ (τ • H F τ x),
    (innerSL ℝ).continuous.comp ((g.Hcont τ).const_smul τ), fun x => (g.Ggrad τ x).hasFDerivAt⟩

lemma Good.Gcont (x : E n) : Continuous fun τ => G F τ x := by
  refine continuous_of_dominated (bound := fun _ => b) (fun τ => (g.int τ x).1)
    (fun τ => ae_of_all _ fun z => g.abs _) (integrable_const _) (ae_of_all _ fun z => ?_)
  exact g.smooth.continuous.comp (by unfold U; fun_prop)

/-- The derivative of `G_τ(x)` in `τ`. -/
lemma Good.Gτ {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) (x : E n) :
    HasDerivAt (fun τ => G F τ x)
      (∫ z, ⟪∇ F (U τ (x, z)), x - (τ / √(1-τ^2)) • z⟫ ∂(gauss n)) τ := by
  have hm : (Measure.dirac x).prod (gauss n) = (gauss n).map (Prod.mk x) := Measure.dirac_prod x
  have pc : Continuous (Prod.mk x : E n → E n × E n) := by fun_prop
  have tr {q : E n × E n → ℝ} (hq : Continuous q) :
      ∫ p, q p ∂((Measure.dirac x).prod (gauss n)) = ∫ z, q (x, z) ∂(gauss n) := by
    rw [hm, integral_map pc.aemeasurable hq.aestronglyMeasurable]
  have := under (μ := (Measure.dirac x).prod (gauss n)) (f := fun _ => 1) (C := 1)
    (by rw [hm, integrable_map_measure (by fun_prop) pc.aemeasurable]
        exact integrable_const ‖x‖) (normInt.comp_snd _) continuous_const g.smooth
    (by simp) g.grad (fun τ => (integrable_const b).mono'
      (g.smooth.continuous.comp (contU τ)).aestronglyMeasurable (ae_of_all _ fun p => g.abs _)) h
  simp only [one_mul] at this
  rw [tr (q := fun p => ⟪∇ F (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫)
    (((gradCont g.smooth).comp (contU τ)).inner (by fun_prop))] at this
  have e : (fun τ => ∫ p, F (U τ p) ∂((Measure.dirac x).prod (gauss n))) = fun τ => G F τ x :=
    funext fun τ => tr (q := fun p => F (U τ p)) (g.smooth.continuous.comp (contU τ))
  rwa [e] at this

lemma Good.logB {y : ℝ} (h1 : a ≤ y) (h2 : y ≤ b) :
    |Real.log y + 1| ≤ |Real.log a| + |Real.log b| + 1 := by
  have l1 := Real.log_le_log g.pos h1
  have l2 := Real.log_le_log (g.pos.trans_le h1) h2
  have := abs_nonneg (Real.log a)
  have := abs_nonneg (Real.log b)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a)]
  · linarith [le_abs_self (Real.log b)]

/-- Step 1: the derivative of `Λ(τ) = E(G_τ(Z) ln G_τ(Z))`. -/
lemma Good.speed {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun τ => ∫ x, φ (G F τ x) ∂(gauss n))
      (τ * ∫ x, ‖H F τ x‖^2 / G F τ x ∂(gauss n)) τ := by
  have D0 := g.D0
  obtain ⟨c, hc1, hc2⟩ := exists_between h.2
  set B := |Real.log a| + |Real.log b| + 1 with hB
  have B0 : 0 ≤ B := by positivity
  let M := ∫ z : E n, ‖z‖ ∂(gauss n)
  let dG : ℝ → E n → ℝ := fun τ x =>
    ∫ z, ⟪∇ F (U τ (x, z)), x - (τ / √(1-τ^2)) • z⟫ ∂(gauss n)
  have ic (τ : ℝ) : Continuous fun p : E n × E n =>
      ⟪∇ F (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫ :=
    ((gradCont g.smooth).comp (contU τ)).inner (by fun_prop)
  have dGm (τ : ℝ) : StronglyMeasurable (dG τ) :=
    (ic τ).stronglyMeasurable.integral_prod_right'
  have dGb (σ : ℝ) (hσ : σ ∈ Ioo 0 c) (x : E n) :
      |dG σ x| ≤ D * (‖x‖ + 1/√(1-c^2) * M) := by
    have hbp : 0 < √(1 - c^2) := Real.sqrt_pos.2 (by nlinarith [h.1])
    have l1 : √(1-c^2) ≤ √(1-σ^2) := Real.sqrt_le_sqrt (by nlinarith [hσ.1, hσ.2])
    have : D * (‖x‖ + 1/√(1-c^2) * M) = ∫ z, D * (‖x‖ + 1/√(1-c^2) * ‖z‖) ∂(gauss n) := by
      rw [integral_const_mul, integral_add (integrable_const _) (normInt.const_mul _),
        integral_const_mul]
      simp [M]
    rw [this]
    refine norm_integral_le_of_norm_le
      (f := fun z => ⟪∇ F (U σ (x, z)), x - (σ / √(1-σ^2)) • z⟫)
      (((integrable_const _).add (normInt.const_mul _)).const_mul _)
      (ae_of_all _ fun z => (norm_inner_le_norm _ _).trans ?_)
    gcongr
    · exact g.grad _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hσ.1.le (sqrt_nonneg _))]
    gcongr
    linarith [hσ.2]
  have Gc (τ : ℝ) := (g.Gsmooth τ).continuous
  let w : E n → ℝ := fun x => Real.log (G F τ x) + 1
  have wc : ContDiff ℝ 1 w :=
    ((g.Gsmooth τ).log fun x => (g.Gpos τ x).ne').add contDiff_const
  have wg (x : E n) : ∇ w x = (τ / G F τ x) • H F τ x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((g.Ggrad τ x).hasFDerivAt.log (g.Gpos τ x).ne').add_const 1
    refine HasFDerivAt.congr_fderiv h1 ?_
    rw [← map_smul, smul_smul]
    congr 2; field_simp
  have wb (x : E n) : |w x| ≤ B := g.logB (g.Glow τ x) (g.Gup τ x)
  have wgb (x : E n) : ‖∇ w x‖ ≤ D / a + D := by
    rw [wg, norm_smul, norm_div, Real.norm_of_nonneg h.1.le, Real.norm_of_nonneg (g.Gpos τ x).le]
    have : τ / G F τ x * ‖H F τ x‖ ≤ 1 / a * D := by
      have := g.pos
      gcongr
      · exact h.2.le
      · exact g.Glow τ x
      · exact g.Hbound τ x
    calc _ ≤ 1 / a * D := this
      _ ≤ _ := by rw [one_div_mul_eq_div]; linarith
  -- differentiate under the mean over `Z`
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gauss n)
    (Ioo_mem_nhds h.1 hc1) (F := fun τ x => φ (G F τ x))
    (F' := fun τ x => (Real.log (G F τ x) + 1) * dG τ x)
    (bound := fun x => B * (D * (‖x‖ + 1/√(1-c^2) * M)))
    (Eventually.of_forall fun σ => (φc.comp (Gc σ)).aestronglyMeasurable) ?_
    (wc.continuous.aestronglyMeasurable.mul (dGm τ).aestronglyMeasurable)
    (ae_of_all _ fun x σ hσ => ?_) ?_ (ae_of_all _ fun x σ hσ => ?_)).2
  · refine d.congr_deriv ?_
    -- the mean over `Z'` first, and the covariance formula for `w` and `F`
    have i1 : Integrable (fun p : E n × E n =>
        w p.1 * ⟪∇ F (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫) ((gauss n).prod (gauss n)) := by
      refine ((prodNorm1.add (prodNorm2.const_mul (τ / √(1-τ^2)))).const_mul (B * D)).mono'
        ((wc.continuous.comp continuous_fst).mul (ic τ)).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, mul_assoc]
      refine mul_le_mul (wb _) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) B0
      refine mul_le_mul (g.grad _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) D0
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg h.1.le (sqrt_nonneg _))]
      exact le_rfl
    have i2 : Integrable (fun p : E n × E n => ⟪∇ w p.1, ∇ F (U τ p)⟫)
        ((gauss n).prod (gauss n)) := by
      refine (integrable_const ((D/a+D) * D)).mono' (((gradCont wc).comp continuous_fst).inner
        ((gradCont g.smooth).comp (contU τ))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (wgb _) (g.grad _) (norm_nonneg _)
        ((norm_nonneg _).trans (wgb 0)))
    have s := Poincare.speed wc g.smooth wb wgb (fun x => (g.grad x).trans
      (by have := div_nonneg D0 g.pos.le; linarith)) h
    rw [integral_prod _ i1, integral_prod _ i2] at s
    calc _ = ∫ x, ∫ z, w x * ⟪∇ F (U τ (x, z)), x - (τ / √(1-τ^2)) • z⟫ ∂(gauss n) ∂(gauss n) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [dG, w]
          rw [integral_const_mul]
      _ = _ := s
      _ = ∫ x, τ * (‖H F τ x‖^2 / G F τ x) ∂(gauss n) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only
          rw [integral_inner (g.intGrad τ x), wg, inner_smul_left]
          change _ * ⟪H F τ x, H F τ x⟫ = _
          rw [real_inner_self_eq_norm_sq]
          simp; ring
      _ = _ := integral_const_mul _ _
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      φc.continuousOn
    exact (integrable_const C).mono' (φc.comp (Gc τ)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _ ⟨g.Glow τ x, g.Gup τ x⟩)
  · rw [norm_mul]
    exact mul_le_mul (g.logB (g.Glow σ x) (g.Gup σ x)) (dGb σ hσ x) (norm_nonneg _) B0
  · exact ((normInt.add (integrable_const _)).const_mul _).const_mul _
  · have h1 := g.Gτ (τ := σ) ⟨hσ.1, hσ.2.trans hc2⟩ x
    exact (Real.hasDerivAt_mul_log (g.Gpos σ x).ne').comp σ h1

/-- Step 1, continuity of `Λ`. -/
lemma Good.Λcont : Continuous fun τ => ∫ x, φ (G F τ x) ∂(gauss n) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    φc.continuousOn
  exact continuous_of_dominated (bound := fun _ => C)
    (fun τ => (φc.comp (g.Gsmooth τ).continuous).aestronglyMeasurable)
    (fun τ => ae_of_all _ fun x => hC _ ⟨g.Glow τ x, g.Gup τ x⟩) (integrable_const _)
    (ae_of_all _ fun x => φc.comp (g.Gcont x))

/-- Step 2: the inequality of Cauchy and Schwarz for the averages. -/
lemma Good.cauchy {τ : ℝ} (h : τ ∈ Icc (0:ℝ) 1) :
    ∫ x, ‖H F τ x‖^2 / G F τ x ∂(gauss n) ≤ ∫ x, ‖∇ F x‖^2 / F x ∂(gauss n) := by
  let q : E n → ℝ := fun y => ‖∇ F y‖^2 / F y
  have Fp (y) : 0 < F y := g.pos.trans_le (g.low y)
  have qc : Continuous q :=
    ((gradCont g.smooth).norm.pow 2).div g.smooth.continuous fun y => (Fp y).ne'
  have q0 (y) : 0 ≤ q y := div_nonneg (sq_nonneg _) (Fp y).le
  have qb (y) : ‖q y‖ ≤ D^2 / a := by
    rw [Real.norm_of_nonneg (q0 y)]
    have := g.pos
    have := g.D0
    simp only [q]
    gcongr
    · exact g.grad y
    · exact g.low y
  have i1 (x : E n) : Integrable (fun z => q (U τ (x, z))) (gauss n) :=
    (integrable_const _).mono' (qc.comp ((contU τ).comp
      (by fun_prop : Continuous fun z : E n => (x, z)))).aestronglyMeasurable
      (ae_of_all _ fun z => qb _)
  have i2 : Integrable (fun p : E n × E n => q (U τ p)) ((gauss n).prod (gauss n)) :=
    (integrable_const _).mono' (qc.comp (contU τ)).aestronglyMeasurable (ae_of_all _ fun z => qb _)
  have pt (x : E n) : ‖H F τ x‖^2 / G F τ x ≤ ∫ z, q (U τ (x, z)) ∂(gauss n) := by
    have Gp := g.Gpos τ x
    set s := ‖H F τ x‖ / G F τ x with hs
    have s0 : 0 ≤ s := div_nonneg (norm_nonneg _) Gp.le
    have h1 : ‖H F τ x‖ ≤ ∫ z, ‖∇ F (U τ (x, z))‖ ∂(gauss n) := norm_integral_le_integral_norm _
    have h2 : ∫ z, 2 * s * ‖∇ F (U τ (x, z))‖ ∂(gauss n)
        ≤ ∫ z, (q (U τ (x, z)) + s^2 * F (U τ (x, z))) ∂(gauss n) := by
      refine integral_mono ((g.intGrad τ x).norm.const_mul _)
        ((i1 x).add ((g.int τ x).const_mul _)) fun z => ?_
      simp only [q]
      set y := U τ (x, z)
      have := Fp y
      have e : ‖∇ F y‖^2 / F y + s^2 * F y - 2 * s * ‖∇ F y‖
          = (‖∇ F y‖ - s * F y)^2 / F y := by field_simp; ring
      have : 0 ≤ (‖∇ F y‖ - s * F y)^2 / F y := by positivity
      linarith
    rw [integral_const_mul, integral_add (i1 x) ((g.int τ x).const_mul _), integral_const_mul]
      at h2
    have h3 : 2 * s * ‖H F τ x‖ ≤ 2 * s * ∫ z, ‖∇ F (U τ (x, z))‖ ∂(gauss n) := by gcongr
    have h4 : s^2 * ∫ z, F (U τ (x, z)) ∂(gauss n) = ‖H F τ x‖^2 / G F τ x := by
      change s^2 * G F τ x = _
      rw [hs]; field_simp
    have h5 : s * ‖H F τ x‖ = ‖H F τ x‖^2 / G F τ x := by rw [hs]; ring
    linarith
  calc _ ≤ ∫ x, ∫ z, q (U τ (x, z)) ∂(gauss n) ∂(gauss n) := by
        refine integral_mono ?_ i2.integral_prod_left pt
        refine (integrable_const (D^2 / a)).mono' (((g.Hcont τ).norm.pow 2).div
          (g.Gsmooth τ).continuous fun x => (g.Gpos τ x).ne').aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (g.Gpos τ x).le)]
        have := g.pos
        have := g.D0
        gcongr
        · exact g.Hbound τ x
        · exact g.Glow τ x
    _ = ∫ p, q (U τ p) ∂((gauss n).prod (gauss n)) := (integral_prod _ i2).symm
    _ = _ := intU h qc

/-- Step 3: the inequality for positive functions. -/
lemma Good.entropy : ∫ x, φ (F x) ∂(gauss n) - φ (∫ x, F x ∂(gauss n))
    ≤ 1/2 * ∫ x, ‖∇ F x‖^2 / F x ∂(gauss n) := by
  set J := ∫ x, ‖∇ F x‖^2 / F x ∂(gauss n) with hJ
  let Λ : ℝ → ℝ := fun τ => ∫ x, φ (G F τ x) ∂(gauss n)
  have dq {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun τ => Λ τ - τ^2/2 * J)
      (τ * ∫ x, ‖H F τ x‖^2 / G F τ x ∂(gauss n) - τ * J) τ := by
    refine ((g.speed h).sub (((hasDerivAt_pow 2 τ).div_const 2).mul_const J)).congr_deriv ?_
    push_cast; ring
  have anti : AntitoneOn (fun τ => Λ τ - τ^2/2 * J) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (g.Λcont.sub (by fun_prop)).continuousOn (fun τ h => ?_) fun τ h => ?_
    · rw [interior_Icc] at h
      exact (dq h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at h
      rw [(dq h).deriv]
      have := mul_le_mul_of_nonneg_left (g.cauchy ⟨h.1.le, h.2.le⟩) h.1.le
      linarith
  have e := anti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have l1 : Λ 1 = ∫ x, φ (F x) ∂(gauss n) := by simp [Λ, G, U]
  have l0 : Λ 0 = φ (∫ x, F x ∂(gauss n)) := by simp [Λ, G, U]
  simp only [l1, l0] at e
  linarith

end

/-- Step 4 for bounded functions with bounded gradients, by `F = f² + ε`. -/
lemma bounded {f : E n → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bf' : ∀ x, ‖∇ f x‖ ≤ C) :
    ∫ x, φ (f x^2) ∂(gauss n) - φ (∫ x, f x^2 ∂(gauss n)) ≤ 2 * ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
  have C0 := (abs_nonneg _).trans (bf 0)
  have fc := hf.continuous
  have f2 (x) : f x^2 ≤ C^2 := by rw [← sq_abs]; gcongr; exact bf x
  have i2 : Integrable (fun x => f x^2) (gauss n) :=
    (integrable_const (C^2)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact f2 x)
  have ig : Integrable (fun x => ‖∇ f x‖^2) (gauss n) :=
    (integrable_const (C^2)).mono' ((gradCont hf).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [norm_pow, norm_norm]; gcongr; exact bf' x)
  have step {ε : ℝ} (hε : 0 < ε) : ∫ x, φ (f x^2 + ε) ∂(gauss n) - φ (∫ x, f x^2 ∂(gauss n) + ε)
      ≤ 2 * ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
    have gr (x : E n) : ∇ (fun x => f x^2 + ε) x = (2 * f x) • ∇ f x := by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := ((((hf.differentiable one_ne_zero) x).hasFDerivAt).pow 2).add_const ε
      refine HasFDerivAt.congr_fderiv h1 ?_
      rw [map_smul, toDual_gradient]
      simp
    have gb (x : E n) : ‖(2 * f x) • ∇ f x‖ ≤ 2 * C * C := by
      rw [norm_smul, norm_mul, Real.norm_of_nonneg zero_le_two]
      gcongr
      · exact bf x
      · exact bf' x
    have g : Good (fun x => f x^2 + ε) ε (C^2 + ε) (2*C*C) :=
      ⟨(hf.pow 2).add contDiff_const, hε, fun x => by nlinarith [sq_nonneg (f x)],
        fun x => by linarith [f2 x], fun x => by rw [gr]; exact gb x⟩
    have e := g.entropy
    rw [integral_add i2 (integrable_const _)] at e
    simp only [integral_const, probReal_univ, one_smul] at e
    refine e.trans ?_
    have : ∫ x, ‖∇ (fun x => f x^2 + ε) x‖^2 / (f x^2 + ε) ∂(gauss n)
        ≤ ∫ x, 4 * ‖∇ f x‖^2 ∂(gauss n) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (ig.const_mul 4)
        (ae_of_all _ fun x => ?_)
      simp only
      rw [gr, norm_smul, div_le_iff₀ (by positivity), mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg hε.le (sq_nonneg ‖∇ f x‖)]
    rw [integral_const_mul] at this
    linarith
  let ε : ℕ → ℝ := fun m => 1/((m:ℝ)+1)
  have ε0 (m) : 0 < ε m := by simp only [ε]; positivity
  have ε1 (m) : ε m ≤ 1 := by
    simp only [ε]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have εt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := C^2+1)).exists_bound_of_continuousOn
    φc.continuousOn
  have t1 : Tendsto (fun m => ∫ x, φ (f x^2 + ε m) ∂(gauss n)) atTop
      (𝓝 (∫ x, φ (f x^2) ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (φc.comp (by fun_prop)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun x => hB _ ⟨by have := ε0 m; positivity,
        add_le_add (f2 x) (ε1 m)⟩) (ae_of_all _ fun x => ?_)
    have : Tendsto (fun m => f x^2 + ε m) atTop (𝓝 (f x^2)) := by simpa using εt.const_add (f x^2)
    exact (φc.tendsto _).comp this
  have t2 : Tendsto (fun m => φ (∫ x, f x^2 ∂(gauss n) + ε m)) atTop
      (𝓝 (φ (∫ x, f x^2 ∂(gauss n)))) := by
    refine (φc.tendsto _).comp ?_
    simpa using εt.const_add (∫ x, f x^2 ∂(gauss n))
  exact le_of_tendsto' (t1.sub t2) fun m => step (ε0 m)

/-- Step 4: the cut-off is removed with Fatou's lemma. -/
lemma unbounded {f : E n → ℝ} (hf : ContDiff ℝ 1 f)
    (i2 : Integrable (fun x => f x^2) (gauss n))
    (ig : Integrable (fun x => ‖∇ f x‖^2) (gauss n)) :
    Integrable (fun x => φ (f x^2)) (gauss n) ∧
    ∫ x, φ (f x^2) ∂(gauss n) - φ (∫ x, f x^2 ∂(gauss n)) ≤ 2 * ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
  obtain ⟨F, c, c0, h1, h2, h3, h4, h5⟩ := cut hf
  have fc := hf.continuous
  have t1 : Tendsto (fun m => ∫ x, F m x^2 ∂(gauss n)) atTop (𝓝 (∫ x, f x^2 ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x^2)
      (fun m => ((h1 m).continuous.pow 2).aestronglyMeasurable) i2
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, ← sq_abs (f x)]
      gcongr; exact h3 m x
    · exact tendsto_const_nhds.congr' ((h5 x).mono fun m hm => by simp only [hm.1])
  have t3 : Tendsto (fun m => ∫ x, ‖∇ (F m) x‖^2 ∂(gauss n)) atTop
      (𝓝 (∫ x, ‖∇ f x‖^2 ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2*‖∇ f x‖^2 + 2*c^2*f x^2)
      (fun m => ((gradCont (h1 m)).norm.pow 2).aestronglyMeasurable)
      ((ig.const_mul 2).add (i2.const_mul (2*c^2)))
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, norm_norm]
      have := pow_le_pow_left₀ (norm_nonneg _) (h4 m x) 2
      nlinarith [sq_nonneg (‖∇ f x‖ - c * |f x|), sq_abs (f x)]
    · exact tendsto_const_nhds.congr' ((h5 x).mono fun m hm => by simp only [hm.2])
  let e := (rexp 1)⁻¹
  have low (y : ℝ) : 0 ≤ φ (y^2) + e := by have := φlow (sq_nonneg y); simp only [e]; linarith
  set B := φ (∫ x, f x^2 ∂(gauss n)) + 2 * ∫ x, ‖∇ f x‖^2 ∂(gauss n) + e with hB
  have meas (m : ℕ) : Measurable fun x => ENNReal.ofReal (φ (F m x^2) + e) := by
    have h : Continuous fun x => φ (F m x^2) := φc.comp ((h1 m).continuous.pow 2)
    exact (h.add continuous_const).measurable.ennreal_ofReal
  have fatou : ∫⁻ x, ENNReal.ofReal (φ (f x^2) + e) ∂(gauss n) ≤ ENNReal.ofReal B := by
    calc _ = ∫⁻ x, liminf (fun m => ENNReal.ofReal (φ (F m x^2) + e)) atTop ∂(gauss n) := by
          refine lintegral_congr fun x => (Tendsto.liminf_eq ?_).symm
          exact tendsto_const_nhds.congr' ((h5 x).mono fun m hm => by simp only [hm.1])
      _ ≤ liminf (fun m => ∫⁻ x, ENNReal.ofReal (φ (F m x^2) + e) ∂(gauss n)) atTop :=
          lintegral_liminf_le meas
      _ ≤ liminf (fun m => ENNReal.ofReal (φ (∫ x, F m x^2 ∂(gauss n))
            + 2 * ∫ x, ‖∇ (F m) x‖^2 ∂(gauss n) + e)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun m => ?_)
          obtain ⟨C, hC⟩ := h2 m
          obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := C^2)).exists_bound_of_continuousOn
            φc.continuousOn
          have i : Integrable (fun x => φ (F m x^2)) (gauss n) :=
            (integrable_const K).mono' (φc.comp ((h1 m).continuous.pow 2)).aestronglyMeasurable
              (ae_of_all _ fun x => hK _ ⟨sq_nonneg _, by
                rw [← sq_abs]; gcongr; exact (hC x).1⟩)
          rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => φ (F m x^2) + e)
            (i.add (integrable_const e)) (ae_of_all _ fun x => low _)]
          have b := bounded (h1 m) (fun x => (hC x).1) fun x => (hC x).2
          apply ENNReal.ofReal_le_ofReal
          rw [integral_add i (integrable_const e)]
          simp only [integral_const, probReal_univ, one_smul]
          linarith
      _ = ENNReal.ofReal B := (ENNReal.tendsto_ofReal
          ((((φc.tendsto _).comp t1).add (t3.const_mul 2)).add_const e)).liminf_eq
  have m : AEStronglyMeasurable (fun x => φ (f x^2) + e) (gauss n) :=
    ((φc.comp (fc.pow 2)).add continuous_const).aestronglyMeasurable
  have i : Integrable (fun x => φ (f x^2) + e) (gauss n) := by
    refine ⟨m, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => low _)]
    exact fatou.trans_lt ENNReal.ofReal_lt_top
  have i' : Integrable (fun x => φ (f x^2)) (gauss n) := by
    refine (i.sub (integrable_const e)).congr (ae_of_all _ fun x => ?_)
    simp
  refine ⟨i', ?_⟩
  have B0 : 0 ≤ B := by
    have := φlow (integral_nonneg (μ := gauss n) (f := fun x => f x^2) fun x => sq_nonneg _)
    have : 0 ≤ ∫ x, ‖∇ f x‖^2 ∂(gauss n) := integral_nonneg fun x => sq_nonneg _
    simp only [hB, e]; linarith
  have := ENNReal.toReal_le_of_le_ofReal B0 fatou
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => low _) m,
    integral_add i' (integrable_const e)] at this
  simp only [integral_const, probReal_univ, one_smul] at this
  linarith

/-- The exponential functions `exp (⟨a,x⟩/2)`. -/
lemma exponential (a : E n) :
    let f : E n → ℝ := fun x => rexp (⟪a, x⟫ / 2)
    ContDiff ℝ 1 f ∧ Integrable (fun x => f x^2) (gauss n) ∧
    Integrable (fun x => ‖∇ f x‖^2) (gauss n) ∧
    ∫ x, φ (f x^2) ∂(gauss n) - φ (∫ x, f x^2 ∂(gauss n)) = ‖a‖^2/2 * rexp (‖a‖^2/2) ∧
    ∫ x, ‖∇ f x‖^2 ∂(gauss n) = ‖a‖^2/4 * rexp (‖a‖^2/2) := by
  intro f
  have fC : ContDiff ℝ 1 f := ((innerSL ℝ a).contDiff.div_const 2).exp
  have L : HasLaw (fun x : E n => ⟪a, x⟫) (gaussianReal 0 (‖a‖^2).toNNReal) (gauss n) :=
    ⟨by fun_prop, linearLaw a⟩
  have v : (((‖a‖^2).toNNReal : ℝ≥0) : ℝ) = ‖a‖^2 := Real.coe_toNNReal _ (by positivity)
  have f2 (x : E n) : f x^2 = rexp (1 * ⟪a, x⟫) := by
    simp only [f]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have M (t : ℝ) : mgf (fun x : E n => ⟪a, x⟫) (gauss n) t = rexp (‖a‖^2 * t^2/2) := by
    rw [mgf_gaussianReal L, v]; simp
  have ex : integrableExpSet (fun x : E n => ⟪a, x⟫) (gauss n) = univ := by
    ext t
    simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖a‖^2).toNNReal) t
    rw [← linearLaw a, integrable_map_measure (by fun_prop) (by fun_prop)] at this
    exact this
  have ie : Integrable (fun x : E n => rexp (1 * ⟪a, x⟫)) (gauss n) := by
    have : (1:ℝ) ∈ integrableExpSet (fun x : E n => ⟪a, x⟫) (gauss n) := by rw [ex]; trivial
    exact this
  have m1 : ∫ x : E n, rexp (1 * ⟪a, x⟫) ∂(gauss n) = rexp (‖a‖^2/2) := by
    have := M 1; simpa [mgf] using this
  have m2 : ∫ x : E n, ⟪a, x⟫ * rexp (1 * ⟪a, x⟫) ∂(gauss n) = ‖a‖^2 * rexp (‖a‖^2/2) := by
    have h1 := hasDerivAt_mgf (X := fun x : E n => ⟪a, x⟫) (μ := gauss n) (t := 1)
      (by rw [ex]; simp)
    have h2 : HasDerivAt (mgf (fun x : E n => ⟪a, x⟫) (gauss n)) (‖a‖^2 * rexp (‖a‖^2/2)) 1 := by
      rw [show mgf (fun x : E n => ⟪a, x⟫) (gauss n) = fun t => rexp (‖a‖^2 * t^2/2) from
        funext M]
      refine ((((hasDerivAt_pow 2 (1:ℝ)).const_mul (‖a‖^2)).div_const 2).exp).congr_deriv ?_
      simp; ring
    exact h1.unique h2
  have gr (x : E n) : ‖∇ f x‖^2 = ‖a‖^2/4 * rexp (1 * ⟪a, x⟫) := by
    have : ∇ f x = (f x / 2) • a := by
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := (((innerSL ℝ a).hasFDerivAt (x := x)).mul_const (2⁻¹ : ℝ)).exp
      refine HasFDerivAt.congr_fderiv h1 ?_
      ext u; simp [f, div_eq_mul_inv]; ring
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← f2]; ring
  refine ⟨fC, ie.congr (ae_of_all _ fun x => (f2 x).symm),
    (ie.const_mul (‖a‖^2/4)).congr (ae_of_all _ fun x => (gr x).symm), ?_, ?_⟩
  · have e (x : E n) : φ (f x^2) = ⟪a, x⟫ * rexp (1 * ⟪a, x⟫) := by
      rw [f2, φ, Real.log_exp]; ring
    simp_rw [e, f2]
    rw [m1, m2, φ, Real.log_exp]; ring
  · simp_rw [gr]
    rw [integral_const_mul, m1]

/-- `prob.gaussian.log-sobolev.proof`. Let `Z` be a standard Gaussian vector in `ℝⁿ`, and let
`f` have continuous first derivatives and `E f(Z)² < ∞`. (i) If `E|∇f(Z)|² < ∞`, then
`f(Z)² ln f(Z)²` is integrable and the logarithmic Sobolev inequality holds. (ii) In every case it
holds with values in `[0,∞]`, where `1/e` is added on both sides so that `y ln y + 1/e ≥ 0`.
(iii) `y ln y ≥ -1/e`. (iv) For `f(x) = exp(⟨a,x⟩/2)` both sides are `|a|²/2 · exp(|a|²/2)`.
(v) For `n ≥ 1` no constant below `2` is possible. (`Real.log 0 = 0`, so `0 ln 0 = 0`.) -/
theorem logSobolev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → E n} (hZ : HasLaw Z (gauss n) P) :
    (∀ f : E n → ℝ, ContDiff ℝ 1 f → Integrable (fun ω => f (Z ω)^2) P →
      (Integrable (fun ω => ‖∇ f (Z ω)‖^2) P →
        Integrable (fun ω => f (Z ω)^2 * Real.log (f (Z ω)^2)) P ∧
        ∫ ω, f (Z ω)^2 * Real.log (f (Z ω)^2) ∂P
          - (∫ ω, f (Z ω)^2 ∂P) * Real.log (∫ ω, f (Z ω)^2 ∂P)
          ≤ 2 * ∫ ω, ‖∇ f (Z ω)‖^2 ∂P) ∧
      ∫⁻ ω, ENNReal.ofReal (f (Z ω)^2 * Real.log (f (Z ω)^2) + (rexp 1)⁻¹) ∂P
        ≤ ENNReal.ofReal ((∫ ω, f (Z ω)^2 ∂P) * Real.log (∫ ω, f (Z ω)^2 ∂P) + (rexp 1)⁻¹)
          + 2 * ∫⁻ ω, ENNReal.ofReal (‖∇ f (Z ω)‖^2) ∂P) ∧
    (∀ y : ℝ, 0 ≤ y → -(rexp 1)⁻¹ ≤ y * Real.log y) ∧
    (∀ a : E n, let f : E n → ℝ := fun x => rexp (⟪a, x⟫ / 2)
      ∫ ω, f (Z ω)^2 * Real.log (f (Z ω)^2) ∂P
          - (∫ ω, f (Z ω)^2 ∂P) * Real.log (∫ ω, f (Z ω)^2 ∂P) = ‖a‖^2/2 * rexp (‖a‖^2/2) ∧
      2 * ∫ ω, ‖∇ f (Z ω)‖^2 ∂P = ‖a‖^2/2 * rexp (‖a‖^2/2)) ∧
    (0 < n → ∀ c : ℝ, (∀ f : E n → ℝ, ContDiff ℝ 1 f → Integrable (fun ω => f (Z ω)^2) P →
      Integrable (fun ω => ‖∇ f (Z ω)‖^2) P →
      ∫ ω, f (Z ω)^2 * Real.log (f (Z ω)^2) ∂P
          - (∫ ω, f (Z ω)^2 ∂P) * Real.log (∫ ω, f (Z ω)^2 ∂P)
          ≤ c * ∫ ω, ‖∇ f (Z ω)‖^2 ∂P) → 2 ≤ c) := by
  have one {q : E n → ℝ} (hq : Continuous q) : ∫ ω, q (Z ω) ∂P = ∫ x, q x ∂(gauss n) := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hq.aestronglyMeasurable]
  have onel {q : E n → ℝ≥0∞} (hq : Measurable q) :
      ∫⁻ ω, q (Z ω) ∂P = ∫⁻ x, q x ∂(gauss n) := by
    rw [← hZ.map_eq, lintegral_map' hq.aemeasurable hZ.aemeasurable]
  have onei {q : E n → ℝ} (hq : Continuous q) :
      Integrable (fun ω => q (Z ω)) P ↔ Integrable q (gauss n) := by
    rw [← hZ.map_eq, integrable_map_measure hq.aestronglyMeasurable hZ.aemeasurable]; rfl
  have c1 {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : Continuous fun x => f x^2 := hf.continuous.pow 2
  have c2 {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : Continuous fun x => φ (f x^2) := φc.comp (c1 hf)
  have c3 {f : E n → ℝ} (hf : ContDiff ℝ 1 f) : Continuous fun x => ‖∇ f x‖^2 :=
    (gradCont hf).norm.pow 2
  have main {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (h2 : Integrable (fun ω => f (Z ω)^2) P)
      (hg : Integrable (fun ω => ‖∇ f (Z ω)‖^2) P) :
      Integrable (fun ω => φ (f (Z ω)^2)) P ∧
        ∫ ω, φ (f (Z ω)^2) ∂P - φ (∫ ω, f (Z ω)^2 ∂P) ≤ 2 * ∫ ω, ‖∇ f (Z ω)‖^2 ∂P := by
    have u := unbounded hf ((onei (c1 hf)).1 h2) ((onei (c3 hf)).1 hg)
    exact ⟨(onei (c2 hf)).2 u.1, by rw [one (c1 hf), one (c2 hf), one (c3 hf)]; exact u.2⟩
  refine ⟨fun f hf h2 => ⟨main hf h2, ?_⟩, fun y hy => φlow hy, fun a => ?_, fun hn c hc => ?_⟩
  · change ∫⁻ ω, ENNReal.ofReal (φ (f (Z ω)^2) + (rexp 1)⁻¹) ∂P
      ≤ ENNReal.ofReal (φ (∫ ω, f (Z ω)^2 ∂P) + (rexp 1)⁻¹) + _
    by_cases h : ∫⁻ ω, ENNReal.ofReal (‖∇ f (Z ω)‖^2) ∂P = ∞
    · rw [h]; simp
    have hg : Integrable (fun ω => ‖∇ f (Z ω)‖^2) P := by
      refine ⟨(c3 hf).measurable.comp_aemeasurable hZ.aemeasurable |>.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
      exact lt_top_iff_ne_top.2 h
    obtain ⟨i, u⟩ := main hf h2 hg
    have p1 := φlow (integral_nonneg (μ := P) (f := fun ω => f (Z ω)^2) fun x => sq_nonneg _)
    have two (r : ℝ) : 2 * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
      rw [ENNReal.ofReal_mul zero_le_two]; simp
    have p2 : 0 ≤ ∫ ω, ‖∇ f (Z ω)‖^2 ∂P := integral_nonneg fun x => sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal
        (f := fun ω => φ (f (Z ω)^2) + (rexp 1)⁻¹) (i.add (integrable_const _)) (ae_of_all _ fun x => by
          have := φlow (sq_nonneg (f (Z x))); simp only [Pi.zero_apply]; linarith),
      two, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_add i (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  · obtain ⟨hf, -, -, e1, e2⟩ := exponential a
    intro f
    change ∫ ω, φ (f (Z ω)^2) ∂P - φ (∫ ω, f (Z ω)^2 ∂P) = _ ∧ _
    rw [one (c1 hf), one (c2 hf), one (c3 hf)]
    exact ⟨e1, by rw [e2]; ring⟩
  · let a : E n := EuclideanSpace.single ⟨0, hn⟩ 1
    have na : ‖a‖ = 1 := by simp [a]
    obtain ⟨hf, i1, i2, e1, e2⟩ := exponential a
    have := hc _ hf ((onei (c1 hf)).2 i1) ((onei (c3 hf)).2 i2)
    change ∫ ω, φ (_) ∂P - φ (∫ ω, _ ∂P) ≤ _ at this
    rw [one (c1 hf), one (c2 hf), one (c3 hf), e1, e2, na] at this
    have p := exp_pos ((1:ℝ)^2/2)
    nlinarith

end Arche.Lessons.GaussianVectors.LogSobolev
