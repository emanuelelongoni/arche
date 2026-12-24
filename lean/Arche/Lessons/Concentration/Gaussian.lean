import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Arche.Lessons.Concentration.GaussianSmoothing

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace ENNReal
namespace Arche.Lessons.Concentration.Gaussian

open GaussianSmoothing (V)

variable {n : ℕ}

/-- The law of a vector with independent standard Gaussian coordinates. -/
abbrev γ (n : ℕ) : Measure (V n) := stdGaussian (V n)

/-! ### Step 1: a quarter turn -/

/-- Position `X_θ = X sin θ + Y cos θ` and velocity `X_θ' = X cos θ - Y sin θ`. -/
def turn (θ : ℝ) (p : V n × V n) : V n × V n :=
  (sin θ • p.1 + cos θ • p.2, cos θ • p.1 - sin θ • p.2)

/-- A combination `aX+bY` with `a²+b²=1` is distributed like `X`. -/
lemma law_combination {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ((γ n).prod (γ n)).map (fun p => a • p.1 + b • p.2) = γ n := by
  have ind : IndepFun (fun p : V n × V n => a • p.1) (fun p => b • p.2) ((γ n).prod (γ n)) :=
    indepFun_prod (X := fun x : V n => a • x) (Y := fun x : V n => b • x) (by fun_prop) (by fun_prop)
  have m1 : ((γ n).prod (γ n)).map (fun p => a • p.1) = (γ n).map (a • ·) := by
    rw [← (measurePreserving_fst (μ := γ n) (ν := γ n)).map_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rw [(measurePreserving_fst (μ := γ n) (ν := γ n)).map_eq]; rfl
  have m2 : ((γ n).prod (γ n)).map (fun p => b • p.2) = (γ n).map (b • ·) := by
    rw [← (measurePreserving_snd (μ := γ n) (ν := γ n)).map_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rw [(measurePreserving_snd (μ := γ n) (ν := γ n)).map_eq]; rfl
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [ind.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop), Pi.mul_apply, m1, m2,
    charFun_map_smul, charFun_map_smul, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have r : -‖a • t‖ ^ 2 / 2 + -‖b • t‖ ^ 2 / 2 = -‖t‖ ^ 2 / 2 := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
    linear_combination (-‖t‖ ^ 2 / 2) * h
  exact_mod_cast r

/-- Position and velocity are independent and distributed like `X`. -/
theorem quarter (θ : ℝ) :
    MeasurePreserving (turn (n := n) θ) ((γ n).prod (γ n)) ((γ n).prod (γ n)) := by
  let P := (γ n).prod (γ n)
  have meas : Measurable (turn (n := n) θ) := by unfold turn; fun_prop
  -- the pair is a Gaussian vector
  let T : V n × V n →L[ℝ] V n × V n :=
    (sin θ • ContinuousLinearMap.fst ℝ (V n) (V n) + cos θ • ContinuousLinearMap.snd ℝ (V n) (V n)).prod
      (cos θ • ContinuousLinearMap.fst ℝ (V n) (V n) - sin θ • ContinuousLinearMap.snd ℝ (V n) (V n))
  have gauss : HasGaussianLaw (fun p => ((turn θ p).1, (turn θ p).2)) P := by
    have : HasGaussianLaw (id : V n × V n → V n × V n) P := IsGaussian.hasGaussianLaw_id
    exact this.map T
  -- and the two parts are uncorrelated
  have mem1 (u : V n) : MemLp (fun p : V n × V n => ⟪u, p.1⟫) 2 P :=
    ((IsGaussian.memLp_two_id (μ := γ n)).const_inner u).comp_measurePreserving measurePreserving_fst
  have mem2 (u : V n) : MemLp (fun p : V n × V n => ⟪u, p.2⟫) 2 P :=
    ((IsGaussian.memLp_two_id (μ := γ n)).const_inner u).comp_measurePreserving measurePreserving_snd
  have cross (u v : V n) : cov[fun p : V n × V n => ⟪u, p.1⟫, fun p => ⟪v, p.2⟫; P] = 0 :=
    (indepFun_prod (μ := γ n) (ν := γ n) (X := fun x : V n => ⟪u, x⟫) (Y := fun x : V n => ⟪v, x⟫)
      (by fun_prop) (by fun_prop)).covariance_eq_zero (mem1 u) (mem2 v)
  have same (u v : V n) : cov[fun p : V n × V n => ⟪u, p.2⟫, fun p => ⟪v, p.2⟫; P] =
      cov[fun p : V n × V n => ⟪u, p.1⟫, fun p => ⟪v, p.1⟫; P] := by
    have a1 := covariance_map (μ := P) (Z := Prod.fst) (X := fun x : V n => ⟪u, x⟫)
      (Y := fun x : V n => ⟪v, x⟫) (by fun_prop) (by fun_prop) (by fun_prop)
    have a2 := covariance_map (μ := P) (Z := Prod.snd) (X := fun x : V n => ⟪u, x⟫)
      (Y := fun x : V n => ⟪v, x⟫) (by fun_prop) (by fun_prop) (by fun_prop)
    rw [(measurePreserving_fst (μ := γ n) (ν := γ n)).map_eq] at a1
    rw [(measurePreserving_snd (μ := γ n) (ν := γ n)).map_eq] at a2
    exact a2.symm.trans a1
  have uncorrelated (u v : V n) :
      cov[fun p => ⟪u, (turn θ p).1⟫, fun p => ⟪v, (turn θ p).2⟫; P] = 0 := by
    have e1 : (fun p : V n × V n => ⟪u, (turn θ p).1⟫) =
        sin θ • (fun p : V n × V n => ⟪u, p.1⟫) + cos θ • fun p : V n × V n => ⟪u, p.2⟫ := by
      funext p; simp [turn, inner_add_right, inner_smul_right]
    have e2 : (fun p : V n × V n => ⟪v, (turn θ p).2⟫) =
        cos θ • (fun p : V n × V n => ⟪v, p.1⟫) + (-sin θ) • fun p : V n × V n => ⟪v, p.2⟫ := by
      funext p; simp [turn, inner_sub_right, inner_smul_right]; ring
    rw [e1, e2, covariance_add_left ((mem1 u).const_smul _) ((mem2 u).const_smul _)
      (((mem1 v).const_smul _).add ((mem2 v).const_smul _)),
      covariance_add_right ((mem1 u).const_smul _) ((mem1 v).const_smul _) ((mem2 v).const_smul _),
      covariance_add_right ((mem2 u).const_smul _) ((mem1 v).const_smul _) ((mem2 v).const_smul _)]
    simp only [covariance_smul_left, covariance_smul_right]
    rw [cross u v, covariance_comm (fun p : V n × V n => ⟪u, p.2⟫) (fun p => ⟪v, p.1⟫), cross v u,
      same u v]
    ring
  have ind := gauss.indepFun_of_covariance_inner uncorrelated
  have l1 : P.map (fun p => (turn θ p).1) = γ n := law_combination (sin_sq_add_cos_sq θ)
  have l2 : P.map (fun p => (turn θ p).2) = γ n := by
    have := law_combination (n := n) (a := cos θ) (b := -sin θ) (by
      rw [neg_sq, add_comm]; exact sin_sq_add_cos_sq θ)
    have e : (fun p : V n × V n => (turn θ p).2) = fun p => cos θ • p.1 + -sin θ • p.2 := by
      funext p; simp [turn, sub_eq_add_neg]
    rw [e]; exact this
  refine ⟨meas, ?_⟩
  have := ind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  rw [l1, l2] at this
  exact this

/-! ### Step 2: the exponential mean -/

variable {f : V n → ℝ} {L : ℝ}

/-- `f(X)-f(Y)` is the integral of `⟨∇f(X_θ), X_θ'⟩` over the quarter turn. -/
lemma path (hf : ContDiff ℝ 1 f) (p : V n × V n) :
    f p.1 - f p.2 = ∫ θ in (0)..(π / 2), fderiv ℝ f (turn θ p).1 (turn θ p).2 := by
  have d (θ : ℝ) : HasDerivAt (fun θ => f (turn θ p).1) (fderiv ℝ f (turn θ p).1 (turn θ p).2) θ := by
    have h1 : HasDerivAt (fun θ => (turn θ p).1) (turn θ p).2 θ := by
      have := ((hasDerivAt_sin θ).smul_const p.1).add ((hasDerivAt_cos θ).smul_const p.2)
      have e : (turn θ p).2 = cos θ • p.1 + -sin θ • p.2 := by simp [turn, sub_eq_add_neg]
      rw [e]; exact this
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ h1
  have c : Continuous fun θ => fderiv ℝ f (turn θ p).1 (turn θ p).2 := by
    have := hf.continuous_fderiv one_ne_zero
    unfold turn; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => d θ) (c.intervalIntegrable _ _)]
  simp [turn]

/-- The uniform distribution on the quarter circle `[0, π/2]`. -/
def angle : Measure ℝ := ENNReal.ofReal (2 / π) • volume.restrict (Ioc 0 (π / 2))

instance : IsProbabilityMeasure angle := ⟨by
  simp only [angle, smul_apply, Measure.restrict_apply_univ, volume_Ioc, smul_eq_mul, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp,
    ENNReal.ofReal_one]⟩

/-- The inequality of Jensen for the mean over the angle. -/
lemma jensen_angle (hf : ContDiff ℝ 1 f) (s : ℝ) (p : V n × V n) :
    ENNReal.ofReal (exp (s * (f p.1 - f p.2))) ≤
      ∫⁻ θ, ENNReal.ofReal (exp (π * s / 2 * fderiv ℝ f (turn θ p).1 (turn θ p).2)) ∂angle := by
  have c : Continuous fun θ => π * s / 2 * fderiv ℝ f (turn θ p).1 (turn θ p).2 := by
    have := hf.continuous_fderiv one_ne_zero
    unfold turn; fun_prop
  have int {g : ℝ → ℝ} (hg : Continuous g) : Integrable g angle :=
    ((hg.integrableOn_Icc (a := 0) (b := π / 2)).mono_set Ioc_subset_Icc_self).smul_measure
      ENNReal.ofReal_ne_top
  have e : s * (f p.1 - f p.2) =
      ∫ θ, π * s / 2 * fderiv ℝ f (turn θ p).1 (turn θ p).2 ∂angle := by
    rw [path hf, intervalIntegral.integral_of_le (by positivity), angle, integral_smul_measure,
      integral_const_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ => exp (π * s / 2 *
      fderiv ℝ f (turn θ p).1 (turn θ p).2)) (int (continuous_exp.comp c))
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le), e]
  exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (by simp) (int c) (int (continuous_exp.comp c)))

/-- The exponential mean of the Gaussian variable `ℓ(X)` with the variance `|ℓ|² ≤ L²`. -/
lemma linear_moment (l : V n →L[ℝ] ℝ) (hl : ‖l‖ ≤ L) (u : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (u * l x)) ∂γ n ≤ ENNReal.ofReal (exp (u ^ 2 * L ^ 2 / 2)) := by
  have g : HasGaussianLaw (fun x => l x) (γ n) :=
    (IsGaussian.hasGaussianLaw_id (μ := γ n)).map l
  have law : HasLaw (fun x => l x) (gaussianReal 0 (Real.toNNReal (‖l‖ ^ 2))) (γ n) := by
    refine ⟨by fun_prop, ?_⟩
    rw [g.map_eq_gaussianReal]
    congr 1
    · exact integral_strongDual_stdGaussian l
    · exact congrArg _ (variance_dual_stdGaussian l)
  have int : Integrable (fun x => exp (u * l x)) (γ n) := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (‖l‖ ^ 2)) u
    rw [← law.map_eq] at this
    exact this.comp_aemeasurable law.aemeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal int (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mgf_gaussianReal law u
  rw [mgf] at this
  rw [this]
  refine exp_le_exp.mpr ?_
  rw [coe_toNNReal _ (sq_nonneg _)]
  have : ‖l‖ ^ 2 ≤ L ^ 2 := by gcongr
  nlinarith [sq_nonneg u]

/-- The exponential mean of `f(X)-f(Y)`. -/
theorem exponential (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (s : ℝ) :
    ∫⁻ p, ENNReal.ofReal (exp (s * (f p.1 - f p.2))) ∂(γ n).prod (γ n) ≤
      ENNReal.ofReal (exp (π ^ 2 * s ^ 2 * L ^ 2 / 8)) := by
  have cf := hf.continuous_fderiv one_ne_zero
  let G : V n × V n → ℝ≥0∞ := fun q => ENNReal.ofReal (exp (π * s / 2 * fderiv ℝ f q.1 q.2))
  have Gm : Measurable G := ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have joint : Measurable fun q : (V n × V n) × ℝ => G (turn q.2 q.1) :=
    Gm.comp (Continuous.measurable (by unfold turn; fun_prop))
  calc _ ≤ ∫⁻ p, ∫⁻ θ, G (turn θ p) ∂angle ∂(γ n).prod (γ n) :=
        lintegral_mono fun p => jensen_angle hf s p
    _ = ∫⁻ θ, ∫⁻ p, G (turn θ p) ∂(γ n).prod (γ n) ∂angle :=
        lintegral_lintegral_swap joint.aemeasurable
    _ = ∫⁻ _θ, ∫⁻ q, G q ∂(γ n).prod (γ n) ∂angle :=
        lintegral_congr fun θ => (quarter θ).lintegral_comp Gm
    _ = ∫⁻ q, G q ∂(γ n).prod (γ n) := by simp
    _ = ∫⁻ x, ∫⁻ y, G (x, y) ∂γ n ∂γ n := lintegral_prod _ Gm.aemeasurable
    _ ≤ ∫⁻ _x, ENNReal.ofReal (exp ((π * s / 2) ^ 2 * L ^ 2 / 2)) ∂γ n :=
        lintegral_mono fun x => linear_moment _ (hL x) _
    _ = _ := by simp only [lintegral_const, measure_univ, mul_one]; congr 2; ring

/-! ### Step 3: the bound for differentiable functions -/

lemma lintegral_exp_pos (hc : Continuous f) (s : ℝ) :
    0 < ∫⁻ x, ENNReal.ofReal (exp (s * f x)) ∂γ n := by
  have m : Measurable fun x => ENNReal.ofReal (exp (s * f x)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  rw [lintegral_pos_iff_support m]
  have : (Function.support fun x => ENNReal.ofReal (exp (s * f x))) = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  rw [this]; simp

/-- The exponential mean of `f(X)-E(f(X))`, by Jensen's inequality for `Y`. -/
lemma centred (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (hi : Integrable f (γ n))
    (s : ℝ) : Integrable (fun x => exp (s * (f x - ∫ y, f y ∂γ n))) (γ n) ∧
      ∫ x, exp (s * (f x - ∫ y, f y ∂γ n)) ∂γ n ≤ exp (π ^ 2 * s ^ 2 * L ^ 2 / 8) := by
  have hc := hf.continuous
  have m (s : ℝ) : Measurable fun x => ENNReal.ofReal (exp (s * f x)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  have prod (s : ℝ) : (∫⁻ x, ENNReal.ofReal (exp (s * f x)) ∂γ n) *
      ∫⁻ y, ENNReal.ofReal (exp (-s * f y)) ∂γ n ≤ ENNReal.ofReal (exp (π ^ 2 * s ^ 2 * L ^ 2 / 8)) := by
    rw [← lintegral_prod_mul (m s).aemeasurable (m (-s)).aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (exponential hf hL s)
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 2; ring
  have int (s : ℝ) : Integrable (fun x => exp (s * f x)) (γ n) := by
    refine ⟨(by fun_prop : Continuous fun x => exp (s * f x)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
    by_contra h
    have := prod s
    rw [not_lt_top_iff.mp h, ENNReal.top_mul (lintegral_exp_pos hc _).ne'] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.mp this)
  have real : (∫ x, exp (s * f x) ∂γ n) * ∫ y, exp (-s * f y) ∂γ n ≤
      exp (π ^ 2 * s ^ 2 * L ^ 2 / 8) := by
    have := prod s
    rw [← ofReal_integral_eq_lintegral_ofReal (int s) (Filter.Eventually.of_forall fun _ => (exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (int (-s))
        (Filter.Eventually.of_forall fun _ => (exp_pos _).le),
      ← ENNReal.ofReal_mul (integral_nonneg fun _ => (exp_pos _).le)] at this
    exact (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp this
  have jensen : exp (-s * ∫ y, f y ∂γ n) ≤ ∫ y, exp (-s * f y) ∂γ n := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp)
      (hi.const_mul _) (int (-s))
  have e : (fun x => exp (s * (f x - ∫ y, f y ∂γ n))) =
      fun x => exp (s * f x) * exp (-s * ∫ y, f y ∂γ n) := by
    funext x; rw [← exp_add]; congr 1; ring
  rw [e, integral_mul_const]
  exact ⟨(int s).mul_const _, (mul_le_mul_of_nonneg_left jensen
    (integral_nonneg fun _ => (exp_pos _).le)).trans real⟩

/-- The bound for a continuously differentiable function. -/
theorem differentiable_bound (h0 : 0 < L) (hf : ContDiff ℝ 1 f) (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (hi : Integrable f (γ n)) {r : ℝ} (hr : 0 ≤ r) :
    (γ n).real {x | r ≤ f x - ∫ y, f y ∂γ n} ≤ exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := by
  let s := 4 * r / (π ^ 2 * L ^ 2)
  obtain ⟨int, le⟩ := centred hf hL hi s
  refine (measure_ge_le_exp_mul_mgf r (by positivity : 0 ≤ s) int).trans ?_
  refine (mul_le_mul_of_nonneg_left le (exp_pos _).le).trans (le_of_eq ?_)
  rw [← exp_add]
  congr 1
  simp only [s]; field_simp; ring

/-! ### Step 4: functions without derivatives -/

theorem lipschitz_bound (h0 : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) {r : ℝ} (hr : 0 ≤ r) :
    (γ n).real {x | r ≤ f x - ∫ y, f y ∂γ n} ≤ exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := by
  have hi : Integrable f (γ n) := by simpa using GaussianSmoothing.integrable_shift hf 1 0
  rcases hr.eq_or_lt with rfl | hr
  · simp
  -- the bound with `r-η` in place of `r`
  have near (η : ℝ) (h1 : 0 < η) (h2 : η < r) :
      (γ n).real {x | r ≤ f x - ∫ y, f y ∂γ n} ≤ exp (-2 * (r - η) ^ 2 / (π ^ 2 * L ^ 2)) := by
    let m := ∫ z, ‖z‖ ∂γ n
    have m0 : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
    let δ := η / (2 * L * (m + 1))
    have δ0 : 0 < δ := by positivity
    let g := GaussianSmoothing.average f δ
    have gi : Integrable g (γ n) := by
      simpa using GaussianSmoothing.integrable_shift (GaussianSmoothing.average_lipschitz hf δ) 1 0
    have close (x) : |g x - f x| ≤ η / 2 := by
      refine (GaussianSmoothing.average_near hf δ0.le x).trans ?_
      have : L * δ * (m + 1) = η / 2 := by simp only [δ]; field_simp
      have : 0 ≤ L * δ := by positivity
      change L * δ * m ≤ η / 2
      linarith
    have means : |∫ y, g y ∂γ n - ∫ y, f y ∂γ n| ≤ η / 2 := by
      rw [← integral_sub gi hi, ← norm_eq_abs]
      simpa using norm_integral_le_of_norm_le_const (μ := γ n) (f := fun y => g y - f y)
        (C := η / 2) (Filter.Eventually.of_forall close)
    have lip : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le' fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact GaussianSmoothing.average_lipschitz hf δ x y
    have b := differentiable_bound h0 (GaussianSmoothing.average_contDiff h0.le hf δ0)
      (fun x => by simpa [coe_toNNReal _ h0.le] using norm_fderiv_le_of_lipschitz ℝ lip (x₀ := x))
      gi (sub_nonneg.mpr h2.le)
    refine le_trans (measureReal_mono fun x hx => ?_) b
    simp only [mem_ofPred_eq] at hx ⊢
    have a1 := abs_le.mp (close x)
    have a2 := abs_le.mp means
    change r - η ≤ g x - ∫ y, g y ∂γ n
    linarith [a1.1, a2.2]
  -- let `η` tend to `0`
  have lim : Filter.Tendsto (fun η : ℝ => exp (-2 * (r - η) ^ 2 / (π ^ 2 * L ^ 2)))
      (nhdsWithin 0 (Ioi 0)) (nhds (exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)))) := by
    have : Continuous fun η : ℝ => exp (-2 * (r - η) ^ 2 / (π ^ 2 * L ^ 2)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη using near η hη.1 hη.2

/-- prob.concentration.gaussian.proof. -/
theorem maureyPisier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (law : ∀ i, P.map (X i) = gaussianReal 0 1) (ind : iIndepFun X P)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (h0 : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ f (WithLp.toLp 2 fun i => X i ω) - ∫ ω, f (WithLp.toLp 2 fun i => X i ω) ∂P} ≤
      exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := by
  have := ind.isProbabilityMeasure
  have hc := GaussianSmoothing.continuous_of_lipschitz hf
  have mX : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have mV : Measurable fun ω => (WithLp.toLp 2 fun i => X i ω : V n) := by fun_prop
  have e : P.map (fun ω => (WithLp.toLp 2 fun i => X i ω : V n)) = γ n := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).mp ind
    simp_rw [law] at h
    rw [γ, ← map_pi_eq_stdGaussian, ← h, Measure.map_map (by fun_prop) mX]
    rfl
  have b := lipschitz_bound h0 hf hr
  rw [← e, integral_map mV.aemeasurable hc.aestronglyMeasurable, map_measureReal_apply mV
    (measurableSet_le measurable_const (hc.measurable.sub_const _))] at b
  exact b

end Arche.Lessons.Concentration.Gaussian
