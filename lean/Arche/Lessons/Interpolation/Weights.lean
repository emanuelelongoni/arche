import Arche.Lessons.Interpolation.Stein

open MeasureTheory Set Complex
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Weights
open SteinDuality SteinStrip Stein

variable {n : ℕ}

/-- `‖f‖_w = (∑ |f(x)|² w(x))^(1/2)`. -/
def nrm (w : Fin n → ℝ) (f : Fin n → ℂ) : ℝ := √(∑ x, ‖f x‖ ^ 2 * w x)

/-- The measure that gives the point `x` the weight `w(x)`. -/
def meas (w : Fin n → ℝ) : Measure (Fin n) := ∑ x, ENNReal.ofReal (w x) • Measure.dirac x

instance (w : Fin n → ℝ) : IsFiniteMeasure (meas w) := ⟨by
  simp only [meas, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩

lemma aesm (w : Fin n → ℝ) (f : Fin n → ℂ) : AEStronglyMeasurable f (meas w) :=
  (measurable_of_finite f).aestronglyMeasurable

/-- The norm of `L²` for this measure is `‖·‖_w`. -/
lemma eLpNorm_meas {w : Fin n → ℝ} (hw : ∀ x, 0 < w x) (f : Fin n → ℂ) :
    eLpNorm f 2 (meas w) = ENNReal.ofReal (nrm w f) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (aesm w f)]
  have h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(meas w) = ENNReal.ofReal (∑ x, ‖f x‖ ^ 2 * w x) := by
    rw [meas, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg fun x _ =>
      mul_nonneg (by positivity) (hw x).le]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
      mul_comm, ← ofReal_norm]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by simp)]; simp
  rw [h, nrm, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun x _ => mul_nonneg (by positivity) (hw x).le) (by simp)]
  simp

lemma integral_meas (w : Fin n → ℝ) (hw : ∀ x, 0 < w x) (f : Fin n → ℂ) :
    ∫ x, f x ∂(meas w) = ∑ x, (w x : ℂ) * f x := by
  rw [meas, integral_finsetSum_measure fun x _ => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw x).le]
    exact real_smul
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Multiplication by `c` moves the weight: `‖c h‖_w = ‖h‖_{w'}` if `|c|² w = w'`. -/
lemma nrm_mul {w w' : Fin n → ℝ} {c : Fin n → ℂ} (hc : ∀ x, ‖c x‖ ^ 2 * w x = w' x)
    (h : Fin n → ℂ) : nrm w (fun x => c x * h x) = nrm w' h := by
  unfold nrm
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hc x, norm_mul]; ring

/-- All functions on a finite set are simple. -/
lemma all_simple (w : Fin n → ℝ) (f : Fin n → ℂ) : f ∈ simples (meas w) :=
  ⟨measurable_of_finite f, finite_range f, measure_lt_top _ _⟩

/-- The entry `m(x)^z = e^{z ln m(x)}`, with `L = ln m(x)`. -/
def pow (L : Fin n → ℝ) (z : ℂ) (x : Fin n) : ℂ := exp (z * L x)

lemma norm_pow_sq (L : Fin n → ℝ) (z : ℂ) (x : Fin n) :
    ‖pow L (z / 2) x‖ ^ 2 = Real.exp (z.re * L x) := by
  have : (z / 2 * (L x : ℂ)).re = z.re / 2 * L x := by
    rw [re_mul_ofReal, div_ofNat_re]
  rw [pow, norm_exp, this, ← Real.exp_natCast_mul]
  congr 1; push_cast; ring

/-- `T_z f = m^{z/2} T (m^{-z/2} f)`. -/
def fam (L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (f : Fin n → ℂ) : Fin n → ℂ :=
  fun x => pow L (z / 2) x * T.mulVec (fun y => pow L (-z / 2) y * f y) x

/-- The same as an operator from the simple functions to the classes of measurable functions. -/
def op (w L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    simples (meas w) →ₗ[ℂ] (Fin n →ₘ[meas w] ℂ) where
  toFun f := AEEqFun.mk (fam L T z f) (aesm w _)
  map_add' f g := by
    rw [AEEqFun.mk_add_mk]
    congr 1; ext x
    have : (fun y => pow L (-z / 2) y * ((f + g : simples (meas w)) : Fin n → ℂ) y) =
        (fun y => pow L (-z / 2) y * (f : Fin n → ℂ) y) +
          fun y => pow L (-z / 2) y * (g : Fin n → ℂ) y := by
      ext y; simp [mul_add]
    simp only [fam, this, Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, AEEqFun.smul_mk]
    congr 1; ext x
    have : (fun y => pow L (-z / 2) y * ((c • f : simples (meas w)) : Fin n → ℂ) y) =
        c • fun y => pow L (-z / 2) y * (f : Fin n → ℂ) y := by
      ext y; simp; ring
    simp only [fam, this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma op_ae (w L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (f : simples (meas w)) :
    op w L T z f =ᵐ[meas w] fam L T z f := AEEqFun.coeFn_mk _ _

lemma int_op (w L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (f : simples (meas w))
    (B : Set (Fin n)) :
    ∫ y in B, op w L T z f y ∂(meas w) = ∫ y in B, fam L T z f y ∂(meas w) :=
  integral_congr_ae (ae_restrict_of_ae (op_ae w L T z f))

/-- The integral over `B` is a finite linear combination of the entries of `T_z`. -/
lemma int_fam {w : Fin n → ℝ} (hw : ∀ x, 0 < w x) (L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) (f : Fin n → ℂ) {B : Set (Fin n)} (hB : MeasurableSet B) :
    ∫ y in B, fam L T z f y ∂(meas w) =
      ∑ x, ∑ y, exp (z * ((L x - L y) / 2 : ℝ)) * ((w x : ℂ) * ind B x * T x y * f y) := by
  rw [← integral_indicator hB, integral_meas w hw]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : B.indicator (fam L T z f) x = ind B x * fam L T z f x := by
    by_cases h : x ∈ B <;> simp [ind, h]
  rw [h1, fam, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : exp (z * ((L x - L y) / 2 : ℝ)) = pow L (z / 2) x * pow L (-z / 2) y := by
    rw [pow, pow, ← exp_add]; congr 1; push_cast; ring
  rw [h2]; ring

/-- Step 1: the family satisfies the conditions on analyticity and growth. -/
lemma admissible {w : Fin n → ℝ} (hw : ∀ x, 0 < w x) (L : Fin n → ℝ)
    (T : Matrix (Fin n) (Fin n) ℂ) : Admissible (op w L T) := by
  intro A B hA hAf hB hBf
  refine ⟨fun z _ => Integrable.of_finite, ?_⟩
  simp only [int_op, int_fam hw L T _ _ hB]
  refine Good.sum _ fun x _ => Good.sum _ fun y _ => Good.mul (F := fun _ => _) ?_ (by fun_prop)
    (D := Real.exp |(L x - L y) / 2|) fun z hz => ?_
  · exact ⟨continuousOn_const, differentiableOn_const _, _, fun z _ =>
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩
  · rw [norm_exp, re_mul_ofReal]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hz.2

lemma eLpNorm_op {w : Fin n → ℝ} (hw : ∀ x, 0 < w x) (L : Fin n → ℝ) (T : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) (f : simples (meas w)) :
    eLpNorm (op w L T z f) 2 (meas w) = ENNReal.ofReal (nrm w (fam L T z f)) := by
  rw [← eLpNorm_meas hw]
  exact eLpNorm_congr_ae (op_ae w L T z f)

/-- **x.ana.interpolation.weights.solution** -/
theorem weights (T : Matrix (Fin n) (Fin n) ℂ) {w₀ w₁ : Fin n → ℝ} (h₀ : ∀ x, 0 < w₀ x)
    (h₁ : ∀ x, 0 < w₁ x) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hT₀ : ∀ f : Fin n → ℂ, nrm w₀ (T.mulVec f) ≤ M₀ * nrm w₀ f)
    (hT₁ : ∀ f : Fin n → ℂ, nrm w₁ (T.mulVec f) ≤ M₁ * nrm w₁ f)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (f : Fin n → ℂ) :
    nrm (fun x => w₀ x ^ (1 - θ) * w₁ x ^ θ) (T.mulVec f) ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * nrm (fun x => w₀ x ^ (1 - θ) * w₁ x ^ θ) f := by
  -- `L = ln (w₁/w₀)`
  set L : Fin n → ℝ := fun x => Real.log (w₁ x / w₀ x) with hL
  have hexp : ∀ (t : ℝ) x, Real.exp (t * L x) = (w₁ x / w₀ x) ^ t := fun t x => by
    rw [Real.rpow_def_of_pos (div_pos (h₁ x) (h₀ x)), mul_comm]
  have hre : ∀ z : ℂ, (-z).re = -z.re := fun z => rfl
  -- Step 2: the edge `Re z = 0`
  have e₀ : ∀ (f : Fin n → ℂ) (y : ℝ), nrm w₀ (fam L T (y * I) f) ≤ M₀ * nrm w₀ f := by
    intro f y
    have hy : ((y : ℂ) * I).re = 0 := by simp
    unfold fam
    rw [nrm_mul (w' := w₀) fun x => by rw [norm_pow_sq, hy]; simp]
    refine (hT₀ _).trans (le_of_eq ?_)
    rw [nrm_mul (w' := w₀) fun x => by rw [norm_pow_sq, hre, hy]; simp]
  -- Step 2: the edge `Re z = 1`
  have e₁ : ∀ (f : Fin n → ℂ) (y : ℝ), nrm w₀ (fam L T (1 + y * I) f) ≤ M₁ * nrm w₀ f := by
    intro f y
    have hy : (1 + (y : ℂ) * I).re = 1 := by simp
    unfold fam
    rw [nrm_mul (w' := w₁) fun x => by
      rw [norm_pow_sq, hy, hexp, Real.rpow_one, div_mul_cancel₀ _ (h₀ x).ne']]
    refine (hT₁ _).trans (le_of_eq ?_)
    rw [nrm_mul (w' := w₀) fun x => by
      rw [norm_pow_sq, hre, hy, hexp, Real.rpow_neg_one, inv_div, div_mul_cancel₀ _ (h₁ x).ne']]
  -- Step 3: the theorem of Stein with all exponents `2` and `a = 0`
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hθ.le]; simp
  have hs : ∀ f : Fin n → ℂ, nrm w₀ (fam L T θ f) ≤ M₀ ^ (1 - θ) * M₁ ^ θ * nrm w₀ f := by
    intro f
    have hn : ∀ g, 0 ≤ nrm w₀ g := fun g => Real.sqrt_nonneg _
    have := stein (op w₀ L T) (admissible h₀ L T) (p₀ := 2) (p₁ := 2) (q₀ := 2) (q₁ := 2)
      (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM₀ hM₁
      (a := 0) le_rfl hθ hθ'
      (fun f y => by
        rw [eLpNorm_op h₀, eLpNorm_meas h₀, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simpa using e₀ f y))
      (fun f y => by
        rw [eLpNorm_op h₀, eLpNorm_meas h₀, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by simpa using e₁ f y))
      h2 h2 ⟨f, all_simple w₀ f⟩
    rw [eLpNorm_op h₀, eLpNorm_meas h₀, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hn _))] at this
    simpa using this
  -- the weight between them
  have hw : ∀ x, ‖pow L ((θ : ℂ) / 2) x‖ ^ 2 * w₀ x = w₀ x ^ (1 - θ) * w₁ x ^ θ := by
    intro x
    rw [norm_pow_sq, ofReal_re, hexp, Real.div_rpow (h₁ x).le (h₀ x).le, Real.rpow_sub (h₀ x),
      Real.rpow_one]
    field_simp
  have key := hs fun x => pow L ((θ : ℂ) / 2) x * f x
  have hcancel : (fun y => pow L (-(θ : ℂ) / 2) y * (pow L ((θ : ℂ) / 2) y * f y)) = f := by
    ext y
    rw [← mul_assoc, pow, pow, ← exp_add]
    have : -(θ : ℂ) / 2 * L y + θ / 2 * L y = 0 := by ring
    rw [this, exp_zero, one_mul]
  unfold fam at key
  rw [hcancel, nrm_mul hw, nrm_mul hw] at key
  exact key

end Arche.Lessons.Interpolation.Weights
