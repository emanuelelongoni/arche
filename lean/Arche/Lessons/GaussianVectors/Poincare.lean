import Arche.Lessons.GaussianVectors.SharedAnalysis

/-!
The covariance formula along a quarter circle and Poincaré's inequality for a standard
Gaussian vector.
-/

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped Gradient RealInnerProductSpace ENNReal NNReal

namespace Arche.Lessons.GaussianVectors.Poincare

open SharedAnalysis

variable {n : ℕ}

/-- The vector `τ x + √(1-τ²) y`. -/
noncomputable def U (τ : ℝ) (p : E n × E n) : E n := τ • p.1 + √(1 - τ^2) • p.2

lemma contU (τ : ℝ) : Continuous (U (n := n) τ) := by unfold U; fun_prop

lemma onCircle {τ : ℝ} (h : τ ∈ Icc (0:ℝ) 1) : τ^2 + √(1 - τ^2)^2 = 1 := by
  rw [Real.sq_sqrt (by nlinarith [h.1, h.2])]; ring

lemma lawU {τ : ℝ} (h : τ ∈ Icc (0:ℝ) 1) :
    ((gauss n).prod (gauss n)).map (U τ) = gauss n := turned (onCircle h)

lemma intU {τ : ℝ} (h : τ ∈ Icc (0:ℝ) 1) {q : E n → ℝ} (hq : Continuous q) :
    ∫ p, q (U τ p) ∂((gauss n).prod (gauss n)) = ∫ x, q x ∂(gauss n) := by
  conv_rhs => rw [← lawU h]
  rw [integral_map (contU τ).aemeasurable hq.aestronglyMeasurable]

/-- Step 1, continuity. -/
lemma continuity {μ : Measure (E n × E n)} [IsFiniteMeasure μ] {f : E n → ℝ} {g : E n → ℝ}
    (hf : Continuous f) (hg : Continuous g) {C D : ℝ} (bf : ∀ x, |f x| ≤ C)
    (bg : ∀ x, |g x| ≤ D) : Continuous fun τ => ∫ p, f p.1 * g (U τ p) ∂μ := by
  refine continuous_of_dominated (bound := fun _ => C * D) (fun τ => ?_)
    (fun τ => ae_of_all _ fun p => ?_) (integrable_const _) (ae_of_all _ fun p => ?_)
  · have := contU (n := n) τ
    exact ((hf.comp continuous_fst).mul (hg.comp this)).aestronglyMeasurable
  · rw [norm_mul]
    have := (abs_nonneg _).trans (bf 0)
    gcongr
    · exact bf _
    · exact bg _
  · unfold U; fun_prop

/-- Step 1, differentiation under the mean. The law of the pair may be any finite measure with
finite first moments. -/
lemma under {μ : Measure (E n × E n)} [IsFiniteMeasure μ]
    (m1 : Integrable (fun p => ‖p.1‖) μ) (m2 : Integrable (fun p => ‖p.2‖) μ)
    {f g : E n → ℝ} (hf : Continuous f) (hg : ContDiff ℝ 1 g) {C D : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, ‖∇ g x‖ ≤ D) (ig : ∀ τ, Integrable (fun p => g (U τ p)) μ)
    {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun τ => ∫ p, f p.1 * g (U τ p) ∂μ)
      (∫ p, f p.1 * ⟪∇ g (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫ ∂μ) τ := by
  obtain ⟨b, hb1, hb2⟩ := exists_between h.2
  have hs : Ioo 0 b ∈ 𝓝 τ := Ioo_mem_nhds h.1 hb1
  have C0 := (abs_nonneg _).trans (bf 0)
  have D0 := (norm_nonneg _).trans (bg 0)
  have hbp : 0 < √(1 - b^2) := Real.sqrt_pos.2 (by nlinarith [h.1])
  have gc := gradCont hg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := fun τ p => f p.1 * g (U τ p))
    (F' := fun τ p => f p.1 * ⟪∇ g (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫)
    (bound := fun p => C * (D * (‖p.1‖ + (1 / √(1-b^2)) * ‖p.2‖)))
    (Eventually.of_forall fun σ => ?_) ?_ ?_ (ae_of_all _ fun p σ hσ => ?_) ?_
    (ae_of_all _ fun p σ hσ => ?_)).2
  · have := contU (n := n) σ
    exact ((hf.comp continuous_fst).mul (hg.continuous.comp this)).aestronglyMeasurable
  · exact (ig τ).bdd_mul (hf.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => bf _)
  · have := gc.comp (contU (n := n) τ)
    refine Continuous.aestronglyMeasurable ?_
    exact (hf.comp continuous_fst).mul (this.inner (by fun_prop))
  · have l1 : √(1-b^2) ≤ √(1-σ^2) := Real.sqrt_le_sqrt (by nlinarith [hσ.1, hσ.2])
    rw [norm_mul]
    gcongr
    · exact bf _
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    · exact bg _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hσ.1.le (sqrt_nonneg _))]
    gcongr
    linarith [hσ.2]
  · exact ((m1.add (m2.const_mul _)).const_mul _).const_mul _
  · have pos : 0 < 1 - σ^2 := by nlinarith [hσ.1, hσ.2]
    have d1 : HasDerivAt (fun σ => √(1-σ^2)) (-(σ / √(1-σ^2))) σ := by
      have := ((hasDerivAt_pow 2 σ).const_sub 1).sqrt pos.ne'
      refine this.congr_deriv ?_
      have := (Real.sqrt_pos.2 pos).ne'
      field_simp
      simp [mul_comm]
    have d2 : HasDerivAt (fun σ => U σ p) (p.1 - (σ / √(1-σ^2)) • p.2) σ := by
      have : HasDerivAt (fun σ => U σ p) _ σ :=
        ((hasDerivAt_id σ).smul_const p.1).add (d1.smul_const p.2)
      exact this.congr_deriv (by module)
    have d3 := ((hg.differentiable one_ne_zero) (U σ p)).hasFDerivAt.comp_hasDerivAt σ d2
    rw [inner_gradient_left]
    exact d3.const_mul _

lemma prodNorm1 : Integrable (fun p : E n × E n => ‖p.1‖) ((gauss n).prod (gauss n)) :=
  normInt.comp_fst _
lemma prodNorm2 : Integrable (fun p : E n × E n => ‖p.2‖) ((gauss n).prod (gauss n)) :=
  normInt.comp_snd _

/-- Step 1, integration by parts in the direction `V = κ Z - τ Z'`, which is independent
of `U`. -/
lemma speed {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {C D : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bf' : ∀ x, ‖∇ f x‖ ≤ D) (bg : ∀ x, ‖∇ g x‖ ≤ D)
    {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) :
    ∫ p, f p.1 * ⟪∇ g (U τ p), p.1 - (τ / √(1-τ^2)) • p.2⟫ ∂((gauss n).prod (gauss n))
      = ∫ p, ⟪∇ f p.1, ∇ g (U τ p)⟫ ∂((gauss n).prod (gauss n)) := by
  set κ := √(1-τ^2) with hκ
  have κ0 : 0 < κ := Real.sqrt_pos.2 (by nlinarith [h.1, h.2])
  have circ : τ^2 + κ^2 = 1 := onCircle ⟨h.1.le, h.2.le⟩
  have C0 := (abs_nonneg _).trans (bf 0)
  have D0 := (norm_nonneg _).trans (bg 0)
  have gf := gradCont hf
  have gg := gradCont hg
  have fc := hf.continuous
  let R : E n × E n → E n × E n := fun p => (τ • p.1 + κ • p.2, κ • p.1 - τ • p.2)
  have Rc : Continuous R := by fun_prop
  have back (p : E n × E n) : τ • (R p).1 + κ • (R p).2 = p.1 := by
    simp only [R]
    calc _ = (τ^2 + κ^2) • p.1 := by module
      _ = p.1 := by rw [circ, one_smul]
  have dir (p : E n × E n) : p.1 - (τ/κ) • p.2 = κ⁻¹ • (R p).2 := by
    simp only [R, smul_sub, smul_smul, inv_mul_cancel₀ κ0.ne', one_smul]
    congr 2; ring
  -- in the variables `u = U`, `v = V`
  let Φ : E n × E n → ℝ := fun q => κ⁻¹ * (⟪∇ g q.1, q.2⟫ * f (τ • q.1 + κ • q.2))
  let Ψ : E n × E n → ℝ := fun q => ⟪∇ f (τ • q.1 + κ • q.2), ∇ g q.1⟫
  have Φc : Continuous Φ := by
    refine continuous_const.mul (((gg.comp continuous_fst).inner continuous_snd).mul ?_)
    fun_prop
  have Ψc : Continuous Ψ :=
    (gf.comp (by fun_prop : Continuous fun q : E n × E n => τ • q.1 + κ • q.2)).inner
      (gg.comp continuous_fst)
  have e1 : ∫ p, f p.1 * ⟪∇ g (U τ p), p.1 - (τ / κ) • p.2⟫ ∂((gauss n).prod (gauss n))
      = ∫ q, Φ q ∂((gauss n).prod (gauss n)) := by
    conv_rhs => rw [← rotate (n := n) circ]
    rw [integral_map Rc.aemeasurable Φc.aestronglyMeasurable]
    congr with p
    simp only [Φ]
    rw [back p, dir p, inner_smul_right]
    simp only [R, U, ← hκ]; ring
  have e2 : ∫ p, ⟪∇ f p.1, ∇ g (U τ p)⟫ ∂((gauss n).prod (gauss n))
      = ∫ q, Ψ q ∂((gauss n).prod (gauss n)) := by
    conv_rhs => rw [← rotate (n := n) circ]
    rw [integral_map Rc.aemeasurable Ψc.aestronglyMeasurable]
    congr with p
    simp only [Ψ]
    rw [back p]
    simp only [R, U, ← hκ]
  have Φi : Integrable Φ ((gauss n).prod (gauss n)) := by
    refine (prodNorm2.const_mul (κ⁻¹ * (D * C))).mono' Φc.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    simp only [Φ, norm_mul, norm_inv, Real.norm_of_nonneg κ0.le]
    calc _ ≤ κ⁻¹ * ((D * ‖q.2‖) * C) := by
          gcongr
          · exact (norm_inner_le_norm _ _).trans (by gcongr; exact bg _)
          · exact bf _
      _ = _ := by ring
  have Ψi : Integrable Ψ ((gauss n).prod (gauss n)) :=
    (integrable_const (D * D)).mono' Ψc.aestronglyMeasurable (ae_of_all _ fun q =>
      (norm_inner_le_norm _ _).trans (by gcongr; exacts [bf' _, bg _]))
  rw [e1, e2, integral_prod _ Φi, integral_prod _ Ψi]
  congr with u
  -- fix the value `u` and put `k(v) = f(τ u + κ v)`
  let k : E n → ℝ := fun v => f (τ • u + κ • v)
  have kd (v : E n) : HasFDerivAt k (κ • fderiv ℝ f (τ • u + κ • v)) v := by
    have a : HasFDerivAt (fun v : E n => τ • u + κ • v) (κ • ContinuousLinearMap.id ℝ (E n)) v :=
      ((hasFDerivAt_id v).const_smul κ).const_add _
    have : HasFDerivAt k _ v :=
      ((hf.differentiable one_ne_zero) (τ • u + κ • v)).hasFDerivAt.comp v a
    exact this.congr_fderiv (by ext; simp)
  have kc : ContDiff ℝ 1 k := hf.comp (contDiff_const.add (contDiff_const_smul κ))
  have := parts kc (C := κ * D) (fun v => by
    rw [(kd v).fderiv, norm_smul, Real.norm_of_nonneg κ0.le, ← normGrad]
    gcongr; exact bf' _) (∇ g u)
  simp only [Φ, Ψ]
  rw [integral_const_mul, this, ← integral_const_mul]
  congr with v
  rw [(kd v).fderiv, inner_gradient_left]
  simp [κ0.ne']

/-- The mean of the product of gradients. -/
noncomputable def D (f g : E n → ℝ) (τ : ℝ) : ℝ :=
  ∫ p, ⟪∇ f p.1, ∇ g (U τ p)⟫ ∂((gauss n).prod (gauss n))

lemma contD {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (bf' : ∀ x, ‖∇ f x‖ ≤ C) (bg' : ∀ x, ‖∇ g x‖ ≤ C) : Continuous (D f g) := by
  have C0 := (norm_nonneg _).trans (bf' 0)
  refine continuous_of_dominated (bound := fun _ => C * C) (fun τ => ?_)
    (fun τ => ae_of_all _ fun p => ?_) (integrable_const _) (ae_of_all _ fun p => ?_)
  · exact (((gradCont hf).comp continuous_fst).inner
      ((gradCont hg).comp (contU τ))).aestronglyMeasurable
  · exact (norm_inner_le_norm _ _).trans (by gcongr; exacts [bf' _, bg' _])
  · exact continuous_const.inner ((gradCont hg).comp (by unfold U; fun_prop))

/-- Part (a), Step 1. -/
lemma derivative {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ C) (bf' : ∀ x, ‖∇ f x‖ ≤ C)
    (bg' : ∀ x, ‖∇ g x‖ ≤ C) {τ : ℝ} (h : τ ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun τ => ∫ p, f p.1 * g (U τ p) ∂((gauss n).prod (gauss n))) (D f g τ) τ := by
  have := under prodNorm1 prodNorm2 hf.continuous hg bf bg' (fun τ =>
    (integrable_const C).mono' (hg.continuous.comp (contU τ)).aestronglyMeasurable
      (ae_of_all _ fun p => bg _)) h
  rwa [speed hf hg bf bf' bg' h] at this

/-- Part (a), Step 2. -/
lemma formula {f g : E n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ C) (bf' : ∀ x, ‖∇ f x‖ ≤ C)
    (bg' : ∀ x, ‖∇ g x‖ ≤ C) :
    ∫ x, f x * g x ∂(gauss n) - (∫ x, f x ∂(gauss n)) * ∫ x, g x ∂(gauss n)
      = ∫ τ in (0:ℝ)..1, D f g τ := by
  have C0 := (abs_nonneg _).trans (bf 0)
  have Dc := contD hf hg bf' bg'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuity hf.continuous hg.continuous bf bg).continuousOn
    (fun τ h => derivative hf hg bf bg bf' bg' h) (Dc.intervalIntegrable _ _)]
  congr 1
  · have := integral_fun_fst (μ := gauss n) (ν := gauss n) (fun x => f x * g x)
    simpa [U] using this.symm
  · simp only [U]
    simp [integral_prod_mul]

/-- Step 3: the inequality for bounded functions with bounded gradients. -/
lemma bounded {f : E n → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (bf' : ∀ x, ‖∇ f x‖ ≤ C) :
    ∫ x, f x^2 ∂(gauss n) - (∫ x, f x ∂(gauss n))^2 ≤ ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
  have C0 := (abs_nonneg _).trans (bf 0)
  have gf := gradCont hf
  have qc : Continuous fun x => ‖∇ f x‖^2 := gf.norm.pow 2
  have qb (x) : ‖‖∇ f x‖^2‖ ≤ C^2 := by
    rw [norm_pow, norm_norm]; gcongr; exact bf' x
  have := formula hf hf bf bf bf' bf'
  simp only [← sq] at this
  rw [this]
  have M (τ : ℝ) (h : τ ∈ Icc (0:ℝ) 1) : D f f τ ≤ ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
    have i1 : Integrable (fun p : E n × E n => ‖∇ f p.1‖^2) ((gauss n).prod (gauss n)) :=
      (integrable_const (C^2)).mono' (qc.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => qb _)
    have i2 : Integrable (fun p : E n × E n => ‖∇ f (U τ p)‖^2) ((gauss n).prod (gauss n)) :=
      (integrable_const (C^2)).mono' (qc.comp (contU τ)).aestronglyMeasurable
        (ae_of_all _ fun p => qb _)
    calc D f f τ ≤ ∫ p, (‖∇ f p.1‖^2 + ‖∇ f (U τ p)‖^2)/2 ∂((gauss n).prod (gauss n)) := by
          refine integral_mono ?_ ((i1.add i2).div_const 2) fun p => ?_
          · exact (integrable_const (C * C)).mono' ((gf.comp continuous_fst).inner
              (gf.comp (contU τ))).aestronglyMeasurable (ae_of_all _ fun p =>
              (norm_inner_le_norm _ _).trans (by gcongr; exacts [bf' _, bf' _]))
          · have := real_inner_le_norm (∇ f p.1) (∇ f (U τ p))
            simp only
            nlinarith [sq_nonneg (‖∇ f p.1‖ - ‖∇ f (U τ p)‖)]
      _ = _ := by
          rw [integral_div, integral_add i1 i2, intU h qc,
            integral_fun_fst (μ := gauss n) (ν := gauss n) (fun x => ‖∇ f x‖^2)]
          simp
  calc ∫ τ in (0:ℝ)..1, D f f τ ≤ ∫ τ in (0:ℝ)..1, ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((contD hf hf bf' bf').intervalIntegrable _ _) (by simp) M
    _ = _ := by simp

/-- Step 4: the cut-off is removed. -/
lemma unbounded {f : E n → ℝ} (hf : ContDiff ℝ 1 f)
    (i2 : Integrable (fun x => f x^2) (gauss n))
    (ig : Integrable (fun x => ‖∇ f x‖^2) (gauss n)) :
    ∫ x, f x^2 ∂(gauss n) - (∫ x, f x ∂(gauss n))^2 ≤ ∫ x, ‖∇ f x‖^2 ∂(gauss n) := by
  obtain ⟨F, c, c0, h1, h2, h3, h4, h5⟩ := cut hf
  have fi : Integrable f (gauss n) :=
    ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 i2).integrable one_le_two
  have t1 : Tendsto (fun m => ∫ x, F m x^2 ∂(gauss n)) atTop (𝓝 (∫ x, f x^2 ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x^2)
      (fun m => ((h1 m).continuous.pow 2).aestronglyMeasurable) i2
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow, ← sq_abs (f x)]
      gcongr; exact h3 m x
    · exact tendsto_const_nhds.congr' ((h5 x).mono fun m hm => by simp only [hm.1])
  have t2 : Tendsto (fun m => ∫ x, F m x ∂(gauss n)) atTop (𝓝 (∫ x, f x ∂(gauss n))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun m => (h1 m).continuous.aestronglyMeasurable) fi.abs
      (fun m => ae_of_all _ fun x => h3 m x) (ae_of_all _ fun x => ?_)
    exact tendsto_const_nhds.congr' ((h5 x).mono fun m hm => hm.1.symm)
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
  refine le_of_tendsto_of_tendsto' (t1.sub (t2.pow 2)) t3 fun m => ?_
  obtain ⟨C, hC⟩ := h2 m
  exact bounded (h1 m) (fun x => (hC x).1) fun x => (hC x).2

/-- Part (b) with the value `∞` allowed on the right. -/
lemma variance {f : E n → ℝ} (hf : ContDiff ℝ 1 f)
    (i2 : Integrable (fun x => f x^2) (gauss n)) :
    ENNReal.ofReal (∫ x, f x^2 ∂(gauss n) - (∫ x, f x ∂(gauss n))^2)
      ≤ ∫⁻ x, ENNReal.ofReal (‖∇ f x‖^2) ∂(gauss n) := by
  by_cases h : ∫⁻ x, ENNReal.ofReal (‖∇ f x‖^2) ∂(gauss n) = ∞
  · rw [h]; exact le_top
  have ig : Integrable (fun x => ‖∇ f x‖^2) (gauss n) := by
    refine ⟨((gradCont hf).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact lt_top_iff_ne_top.2 h
  rw [← ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal (unbounded hf i2 ig)

/-- The law of `⟨a, Z⟩`. -/
lemma linearLaw (a : E n) :
    (gauss n).map (fun x => ⟪a, x⟫) = gaussianReal 0 (‖a‖^2).toNNReal := by
  have := IsGaussian.map_eq_gaussianReal (μ := gauss n) (innerSL ℝ a)
  rw [gauss_eq, variance_dual_stdGaussian, integral_strongDual_stdGaussian] at this
  rw [gauss_eq]
  simpa using this

lemma gradLinear (a x : E n) : ∇ (fun x : E n => ⟪a, x⟫) x = a := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ a).hasFDerivAt

lemma linear (a : E n) : Integrable (fun x : E n => ⟪a, x⟫^2) (gauss n) ∧
    ∫ x, ⟪a, x⟫^2 ∂(gauss n) - (∫ x, ⟪a, x⟫ ∂(gauss n))^2 = ‖a‖^2 := by
  have m : AEMeasurable (fun x : E n => ⟪a, x⟫) (gauss n) := by fun_prop
  have L : HasLaw (fun x : E n => ⟪a, x⟫) (gaussianReal 0 (‖a‖^2).toNNReal) (gauss n) :=
    ⟨m, linearLaw a⟩
  have i : MemLp (fun x : E n => ⟪a, x⟫) 2 (gauss n) := by
    have := memLp_id_gaussianReal' (μ := 0) (v := (‖a‖^2).toNNReal) 2 (by simp)
    rw [← linearLaw a, memLp_map_measure_iff (by fun_prop) m] at this
    exact this
  refine ⟨i.integrable_sq, ?_⟩
  have v := variance_eq_sub i
  rw [L.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at v
  exact v.symm

/-- `prob.gaussian.poincare.proof`. For independent standard Gaussian vectors `Z`, `Z'` in `ℝⁿ`:
the covariance formula (a) with continuity on `[0,1]` and the derivative on `(0,1)`, Poincaré's
inequality (b) for every `C¹` function with `E f(Z)² < ∞` (the right side may be `∞`), equality
for linear functions, and no smaller constant if `n ≥ 1`. -/
theorem poincare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z Z' : Ω → E n} (hZ : HasLaw Z (gauss n) P) (hZ' : HasLaw Z' (gauss n) P)
    (ind : IndepFun Z Z' P) :
    (∀ f g : E n → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∃ C, ∀ x, |f x| ≤ C ∧ |g x| ≤ C ∧ ‖∇ f x‖ ≤ C ∧ ‖∇ g x‖ ≤ C) →
      ContinuousOn (fun τ : ℝ => ∫ ω, f (Z ω) * g (τ • Z ω + √(1-τ^2) • Z' ω) ∂P) (Icc 0 1) ∧
      (∀ τ ∈ Ioo (0:ℝ) 1,
        HasDerivAt (fun τ : ℝ => ∫ ω, f (Z ω) * g (τ • Z ω + √(1-τ^2) • Z' ω) ∂P)
          (∫ ω, ⟪∇ f (Z ω), ∇ g (τ • Z ω + √(1-τ^2) • Z' ω)⟫ ∂P) τ) ∧
      ∫ ω, f (Z ω) * g (Z ω) ∂P - (∫ ω, f (Z ω) ∂P) * ∫ ω, g (Z ω) ∂P
        = ∫ τ in (0:ℝ)..1, ∫ ω, ⟪∇ f (Z ω), ∇ g (τ • Z ω + √(1-τ^2) • Z' ω)⟫ ∂P) ∧
    (∀ f : E n → ℝ, ContDiff ℝ 1 f → Integrable (fun ω => f (Z ω)^2) P →
      Integrable (fun ω => f (Z ω)) P ∧
      ENNReal.ofReal (∫ ω, f (Z ω)^2 ∂P - (∫ ω, f (Z ω) ∂P)^2)
        ≤ ∫⁻ ω, ENNReal.ofReal (‖∇ f (Z ω)‖^2) ∂P) ∧
    (∀ a : E n, Integrable (fun ω => ⟪a, Z ω⟫^2) P ∧
      ∫ ω, ⟪a, Z ω⟫^2 ∂P - (∫ ω, ⟪a, Z ω⟫ ∂P)^2 = ‖a‖^2 ∧
      ∫⁻ ω, ENNReal.ofReal (‖∇ (fun x : E n => ⟪a, x⟫) (Z ω)‖^2) ∂P
        = ENNReal.ofReal (‖a‖^2)) ∧
    (0 < n → ∀ c : ℝ≥0∞, (∀ f : E n → ℝ, ContDiff ℝ 1 f → Integrable (fun ω => f (Z ω)^2) P →
      ENNReal.ofReal (∫ ω, f (Z ω)^2 ∂P - (∫ ω, f (Z ω) ∂P)^2)
        ≤ c * ∫⁻ ω, ENNReal.ofReal (‖∇ f (Z ω)‖^2) ∂P) → 1 ≤ c) := by
  have pair : HasLaw (fun ω => (Z ω, Z' ω)) ((gauss n).prod (gauss n)) P := by
    refine ⟨hZ.aemeasurable.prodMk hZ'.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hZ'.aemeasurable).1 ind,
      hZ.map_eq, hZ'.map_eq]
  have two {q : E n × E n → ℝ} (hq : Continuous q) :
      ∫ ω, q (Z ω, Z' ω) ∂P = ∫ p, q p ∂((gauss n).prod (gauss n)) := by
    rw [← pair.map_eq, integral_map pair.aemeasurable hq.aestronglyMeasurable]
  have one {q : E n → ℝ} (hq : Continuous q) : ∫ ω, q (Z ω) ∂P = ∫ x, q x ∂(gauss n) := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hq.aestronglyMeasurable]
  have onel {q : E n → ℝ≥0∞} (hq : Measurable q) :
      ∫⁻ ω, q (Z ω) ∂P = ∫⁻ x, q x ∂(gauss n) := by
    rw [← hZ.map_eq, lintegral_map' hq.aemeasurable hZ.aemeasurable]
  have onei {q : E n → ℝ} (hq : Continuous q) :
      Integrable (fun ω => q (Z ω)) P ↔ Integrable q (gauss n) := by
    rw [← hZ.map_eq, integrable_map_measure hq.aestronglyMeasurable hZ.aemeasurable]; rfl
  have ql {f : E n → ℝ} (hf : ContDiff ℝ 1 f) :
      Measurable fun x => ENNReal.ofReal (‖∇ f x‖^2) :=
    ((gradCont hf).norm.pow 2).measurable.ennreal_ofReal
  have lin (a : E n) : ContDiff ℝ 1 (fun x : E n => ⟪a, x⟫) := (innerSL ℝ a).contDiff
  have eqs (a : E n) : Integrable (fun ω => ⟪a, Z ω⟫^2) P ∧
      ∫ ω, ⟪a, Z ω⟫^2 ∂P - (∫ ω, ⟪a, Z ω⟫ ∂P)^2 = ‖a‖^2 ∧
      ∫⁻ ω, ENNReal.ofReal (‖∇ (fun x : E n => ⟪a, x⟫) (Z ω)‖^2) ∂P
        = ENNReal.ofReal (‖a‖^2) := by
    refine ⟨(onei (q := fun x => ⟪a, x⟫^2) (by fun_prop)).2 (linear a).1, ?_, ?_⟩
    · rw [one (q := fun x => ⟪a, x⟫^2) (by fun_prop), one (q := fun x => ⟪a, x⟫) (by fun_prop)]
      exact (linear a).2
    · simp [gradLinear]
  refine ⟨fun f g hf hg ⟨C, hC⟩ => ?_, fun f hf h2 => ?_, eqs, fun hn c hc => ?_⟩
  · have bf := fun x => (hC x).1
    have bg := fun x => (hC x).2.1
    have bf' := fun x => (hC x).2.2.1
    have bg' := fun x => (hC x).2.2.2
    have e1 (τ : ℝ) : ∫ ω, f (Z ω) * g (τ • Z ω + √(1-τ^2) • Z' ω) ∂P
        = ∫ p, f p.1 * g (U τ p) ∂((gauss n).prod (gauss n)) :=
      two (q := fun p => f p.1 * g (U τ p))
        ((hf.continuous.comp continuous_fst).mul (hg.continuous.comp (contU τ)))
    have e2 (τ : ℝ) : ∫ ω, ⟪∇ f (Z ω), ∇ g (τ • Z ω + √(1-τ^2) • Z' ω)⟫ ∂P = D f g τ :=
      two (q := fun p => ⟪∇ f p.1, ∇ g (U τ p)⟫)
        (((gradCont hf).comp continuous_fst).inner ((gradCont hg).comp (contU τ)))
    simp only [e1, e2]
    refine ⟨(continuity hf.continuous hg.continuous bf bg).continuousOn,
      fun τ h => derivative hf hg bf bg bf' bg' h, ?_⟩
    rw [one (q := fun x => f x * g x) (hf.continuous.mul hg.continuous), one hf.continuous, one hg.continuous]
    exact formula hf hg bf bg bf' bg'
  · have h2' := (onei (q := fun x => f x^2) (hf.continuous.pow 2)).1 h2
    refine ⟨(onei hf.continuous).2 (((memLp_two_iff_integrable_sq
      hf.continuous.aestronglyMeasurable).2 h2').integrable one_le_two), ?_⟩
    rw [one (q := fun x => f x^2) (hf.continuous.pow 2), one hf.continuous, onel (ql hf)]
    exact variance hf h2'
  · let a : E n := EuclideanSpace.single ⟨0, hn⟩ 1
    have na : ‖a‖ = 1 := by simp [a]
    obtain ⟨i, v, w⟩ := eqs a
    have := hc _ (lin a) i
    rw [v, w, na] at this
    simpa using this

end Arche.Lessons.GaussianVectors.Poincare
