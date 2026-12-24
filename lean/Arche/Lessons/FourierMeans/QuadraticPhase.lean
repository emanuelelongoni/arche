import Arche.Lessons.FourierMeans.Shared
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The multiplier `e^(-πiξ²)` is bounded for no exponent but two
-/

open MeasureTheory Filter Topology Complex Set
open scoped SchwartzMap FourierTransform Real ENNReal NNReal

namespace Arche.Lessons.FourierMeans.QuadraticPhase
noncomputable section

/-! ### Bell curves with a complex width -/

/-- `e^(-π z ξ²)` as a Schwartz function. -/
def W {z : ℂ} (hz : 0 < z.re) : 𝓢(ℝ, ℂ) := (exists_bell hz 0 1).choose

lemma W_apply {z : ℂ} (hz : 0 < z.re) (ξ : ℝ) : W hz ξ = cexp (-π * z * (ξ : ℂ) ^ 2) := by
  rw [W, (exists_bell hz 0 1).choose_spec]; simp

/-- The integral `∫ e^(-π z ξ²) e^(2πixξ) dξ`. -/
def J (x : ℝ) (z : ℂ) : ℂ := ∫ ξ : ℝ, cexp (-π * z * (ξ : ℂ) ^ 2) * cexp ((2 * π * x * ξ : ℝ) * I)

lemma norm_width (z : ℂ) (ξ : ℝ) : ‖cexp (-π * z * (ξ : ℂ) ^ 2)‖ = Real.exp (-(π * z.re) * ξ ^ 2) := by
  have := norm_cexp_neg_mul_sq ((π : ℂ) * z) ξ
  rwa [re_ofReal_mul, ← neg_mul] at this

lemma sq_integrable {c : ℝ} (hc : 0 < c) :
    Integrable fun ξ : ℝ => π * ξ ^ 2 * Real.exp (-c * ξ ^ 2) := by
  obtain ⟨g, hg⟩ := (polyBell_family (b := c) (by simpa using hc) 0).schwartz
    ⟨Polynomial.C (π : ℂ) * Polynomial.X ^ 2, rfl⟩
  refine (g.integrable (μ := volume)).norm.congr (ae_of_all _ fun ξ => ?_)
  simp only [hg, polyBell, norm_mul, norm_cexp_neg_mul_sq, norm_exp_ofReal_mul_I]
  simp [abs_of_pos Real.pi_pos]

/-- For fixed `x` the integral is holomorphic in `z`, on the half plane `Re z > 0`. -/
lemma J_diff (x : ℝ) {z₀ : ℂ} (hz : 0 < z₀.re) : DifferentiableAt ℂ (J x) z₀ := by
  let s : Set ℂ := {z | z₀.re / 2 < z.re}
  have hs : s ∈ 𝓝 z₀ := (isOpen_lt continuous_const continuous_re).mem_nhds
    (show z₀.re / 2 < z₀.re by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F' := fun z (ξ : ℝ) => -π * (ξ : ℂ) ^ 2 * (cexp (-π * z * (ξ : ℂ) ^ 2) *
      cexp ((2 * π * x * ξ : ℝ) * I)))
    (bound := fun ξ => π * ξ ^ 2 * Real.exp (-(π * (z₀.re / 2)) * ξ ^ 2)) hs
    (.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ z hz => ?_)
    (sq_integrable (by positivity)) (ae_of_all _ fun ξ z _ => ?_)).2.differentiableAt
  · refine ((W hz).integrable (μ := volume)).norm.mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, W_apply]
  · rw [norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_width]
    have : ‖(-π : ℂ)‖ * ‖(ξ : ℂ) ^ 2‖ = π * ξ ^ 2 := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    have hz : z₀.re / 2 < z.re := hz
    gcongr
  · have h : HasDerivAt (fun z : ℂ => -π * z * (ξ : ℂ) ^ 2) (-π * 1 * (ξ : ℂ) ^ 2) z :=
      ((hasDerivAt_id z).const_mul _).mul_const _
    convert h.cexp.mul_const (cexp ((2 * π * x * ξ : ℝ) * I)) using 1
    ring

/-- For `z > 0` the formula is the transform of the stretched bell curve. -/
lemma J_pos (x : ℝ) {a : ℝ} (ha : 0 < a) :
    J x a = (a : ℂ) ^ (-1 / 2 : ℂ) * cexp (-π * (x : ℂ) ^ 2 / a) := by
  have hr : 0 < √a := Real.sqrt_pos.mpr ha
  have sq : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, Real.sq_sqrt ha.le]
  have r0 : ((√a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have h := fourier_stretch bell hr (-x)
  rw [fourier_bell, Real.fourier_real_eq_integral_exp_smul] at h
  have e : (fun ξ : ℝ => cexp (↑(-2 * π * ξ * -x) * I) • ((√a : ℂ) * bell (√a * ξ))) =
      fun ξ : ℝ => (√a : ℂ) * (cexp (-π * a * (ξ : ℂ) ^ 2) * cexp ((2 * π * x * ξ : ℝ) * I)) := by
    funext ξ
    rw [bell, ofReal_mul (√a) ξ, mul_pow, sq, smul_eq_mul]
    ring_nf
  rw [e, integral_const_mul] at h
  have h' : J x a = (√a : ℂ)⁻¹ * bell (-x / √a) := by
    rw [← h, J, inv_mul_cancel_left₀ r0]
  have c : (a : ℂ) ^ (-1 / 2 : ℂ) = (√a : ℂ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ha.le, ← cpow_neg]; congr 1; push_cast; ring
  rw [h', c, bell, ofReal_div, div_pow, sq, ofReal_neg, neg_sq, mul_div_assoc]

/-- The formula for all `z` with `Re z > 0`, by the identity theorem. -/
lemma J_eq (x : ℝ) {z : ℂ} (hz : 0 < z.re) :
    J x z = z ^ (-1 / 2 : ℂ) * cexp (-π * (x : ℂ) ^ 2 / z) := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have a1 : AnalyticOnNhd ℂ (J x) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (J_diff x hz).differentiableWithinAt) hU
  have a2 : AnalyticOnNhd ℂ (fun z => z ^ (-1 / 2 : ℂ) * cexp (-π * (x : ℂ) ^ 2 / z)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    have z0 : z ≠ 0 := fun h => by simp [U, h] at hz
    exact ((differentiableAt_id.cpow_const (Or.inl hz)).mul
      (((differentiableAt_const _).div differentiableAt_id z0).cexp)).differentiableWithinAt
  refine a1.eqOn_of_preconnected_of_frequently_eq a2 (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 1) (by simp [U]) ?_ hz
  have lim : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha h
    exact (ne_of_gt (show (1 : ℝ) < a from ha)) (by exact_mod_cast mem_singleton_iff.mp h)
  refine Frequently.filter_mono ?_ lim
  rw [frequently_map]
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact J_pos x (zero_lt_one.trans ha)

/-! ### The family of multipliers -/

/-- `m_s(ξ) = e^(-πisξ²)`. -/
def m (s ξ : ℝ) : ℂ := cexp ((-π * s * ξ ^ 2 : ℝ) * I)

lemma re_width (s : ℝ) : 0 < (1 + s * I : ℂ).re := by simp

/-- `T_{m_s} g` for `g(x) = e^(-πx²)`: the function with the transform `e^(-π(1+is)ξ²)`. -/
def Tg (s : ℝ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (W (re_width s))

/-- The bell curve `g`. -/
def g : 𝓢(ℝ, ℂ) := W (z := 1) (by simp)

lemma g_apply (x : ℝ) : g x = bell x := by rw [g, W_apply, mul_one, bell]

lemma fourier_g (ξ : ℝ) : 𝓕 (g : ℝ → ℂ) ξ = bell ξ := by
  rw [show (g : ℝ → ℂ) = bell from funext g_apply, fourier_bell]

lemma Tg_apply (s x : ℝ) :
    Tg s x = (1 + s * I) ^ (-1 / 2 : ℂ) * cexp (-π * (x : ℂ) ^ 2 / (1 + s * I)) := by
  rw [← J_eq x (re_width s), Tg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq', J]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have e : 2 * π * inner ℝ ξ x = 2 * π * x * ξ := by simp; ring
  simp only [W_apply, smul_eq_mul, e]
  exact mul_comm _ _

/-- `h = T_{m_s} f` for Schwartz functions: `ĥ = m_s f̂`. -/
def Rel (s : ℝ) (f h : 𝓢(ℝ, ℂ)) : Prop := ∀ ξ, 𝓕 (h : ℝ → ℂ) ξ = m s ξ * 𝓕 (f : ℝ → ℂ) ξ

lemma fourier_Tg (s ξ : ℝ) : 𝓕 (Tg s : ℝ → ℂ) ξ = m s ξ * bell ξ := by
  rw [← SchwartzMap.fourier_coe, Tg, FourierTransform.fourier_fourierInv_eq, W_apply, m, bell,
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma rel_g (s : ℝ) : Rel s g (Tg s) := fun ξ => by rw [fourier_Tg, fourier_g]

/-- `T_{m_s} T_{m_{-s}} g = g`, because `m_s m_{-s} = 1`. -/
lemma rel_inv (s : ℝ) : Rel s (Tg (-s)) g := fun ξ => by
  rw [fourier_Tg, fourier_g, ← mul_assoc, m, m, ← Complex.exp_add]
  have : ((-π * s * ξ ^ 2 : ℝ) : ℂ) * I + ((-π * -s * ξ ^ 2 : ℝ) : ℂ) * I = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_mul]

/-- `|T_{m_s} g(x)| = (1+s²)^(-1/4) e^(-πx²/(1+s²))`, with `w = (1+s²)^(-1/2)`. -/
lemma norm_Tg (s x : ℝ) : ‖Tg s x‖ =
    ((1 + s ^ 2) ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * ‖bell ((1 + s ^ 2) ^ (-1 / 2 : ℝ) * x)‖ := by
  have hs : 0 < 1 + s ^ 2 := by positivity
  have nq : ‖(1 + s * I : ℂ)‖ = (1 + s ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Complex.norm_def]; congr 1; simp [normSq_apply]; ring
  have n0 : (1 + s * I : ℂ) ≠ 0 := fun h => by simpa [h] using re_width s
  have e1 : ‖(1 + s * I : ℂ) ^ (-1 / 2 : ℂ)‖ = ((1 + s ^ 2) ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, nq,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le]
    norm_num
  have e2 : (-π * (x : ℂ) ^ 2 / (1 + s * I)).re = -π * ((1 + s ^ 2) ^ (-1 / 2 : ℝ) * x) ^ 2 := by
    have : (((1 + s ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 : ℝ) = (1 + s ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg_one]; norm_num
    rw [mul_pow, this, show (-π * (x : ℂ) ^ 2 / (1 + s * I)) = ((-π * x ^ 2 : ℝ) : ℂ) * (1 + s * I)⁻¹ by
      push_cast; rw [div_eq_mul_inv], re_ofReal_mul, inv_re]
    simp only [normSq_apply, add_re, one_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, add_im, one_im, mul_im]
    ring_nf
  rw [Tg_apply, norm_mul, e1, Complex.norm_exp, e2, norm_bell]

/-! ### Norms -/

/-- `‖f‖_p` for `1 ≤ p < ∞`. -/
def N (p : ℝ) (f : ℝ → ℂ) : ℝ := (∫ x, ‖f x‖ ^ p) ^ (1 / p)

lemma N_stretch {p a : ℝ} (ha : 0 < a) (f : ℝ → ℂ) :
    N p (fun x => f (a * x)) = a ^ (-(1 / p)) * N p f := by
  have h := Measure.integral_comp_mul_left (fun y => ‖f y‖ ^ p) a
  rw [N, h, smul_eq_mul, abs_of_pos (inv_pos.mpr ha), Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, N]

/-- `‖T_{m_s} g‖_p / ‖g‖_p = (1+s²)^(1/(2p) - 1/4)`. -/
lemma N_Tg {p : ℝ} (hp : 0 < p) (s : ℝ) :
    N p (Tg s) = (1 + s ^ 2) ^ (1 / (2 * p) - 1 / 4) * N p g := by
  have hs : 0 < 1 + s ^ 2 := by positivity
  set w := (1 + s ^ 2) ^ (-1 / 2 : ℝ) with hw
  have w0 : 0 < w := Real.rpow_pos_of_pos hs _
  have : N p (Tg s) = w ^ (1 / 2 : ℝ) * N p (fun x => bell (w * x)) := by
    unfold N
    simp_rw [norm_Tg, ← hw, Real.mul_rpow (Real.rpow_nonneg w0.le _) (norm_nonneg _)]
    rw [integral_const_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [this, N_stretch w0, ← mul_assoc, ← Real.rpow_add w0, hw, ← Real.rpow_mul hs.le,
    show (g : ℝ → ℂ) = bell from funext g_apply]
  congr 2
  field_simp
  ring

lemma N_g_pos {p : ℝ} (hp : 0 < p) : 0 < N p g := by
  refine Real.rpow_pos_of_pos ?_ _
  have : (fun x => ‖g x‖ ^ p) = fun x : ℝ => Real.exp (-(π * p) * x ^ 2) := by
    funext x
    rw [g_apply, norm_bell, ← Real.exp_mul]; ring_nf
  rw [this, integral_gaussian]
  have := Real.pi_pos
  positivity

lemma eLpNorm_eq {p : ℝ} (hp : 0 < p) (f : 𝓢(ℝ, ℂ)) :
    eLpNorm f (ENNReal.ofReal p) volume = ENNReal.ofReal (N p f) := by
  have p0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [MemLp.eLpNorm_eq_integral_rpow_norm p0 ENNReal.ofReal_ne_top (f.memLp _ p0 volume),
    ENNReal.toReal_ofReal hp.le, N, one_div]

/-! ### One multiplier is enough -/

/-- `f_s(x) = f(a x)` with `a = √s`. -/
def str {a : ℝ} (ha : a ≠ 0) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toContinuousLinearEquiv f

lemma str_coe {a : ℝ} (ha : a ≠ 0) (f : 𝓢(ℝ, ℂ)) : (str ha f : ℝ → ℂ) = fun x => f (a * x) := by
  funext x; simp [str]

lemma fourier_str {a : ℝ} (ha : 0 < a) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (str ha.ne' f : ℝ → ℂ) ξ = (a : ℂ)⁻¹ * 𝓕 (f : ℝ → ℂ) (ξ / a) := by
  have a0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [← fourier_stretch f ha, str_coe, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  congr 1
  funext x
  simp only [Circle.smul_def, smul_eq_mul]
  field_simp

/-- `T_{m_1} f_s = (T_{m_s} f)_s`. -/
lemma rel_str {s : ℝ} (hs : 0 < s) {f h : 𝓢(ℝ, ℂ)} (r : Rel s f h) :
    Rel 1 (str (Real.sqrt_pos.mpr hs).ne' f) (str (Real.sqrt_pos.mpr hs).ne' h) := by
  intro ξ
  have : m s (ξ / √s) = m 1 ξ := by
    rw [m, m, div_pow, Real.sq_sqrt hs.le]; congr 3; field_simp
  rw [fourier_str (Real.sqrt_pos.mpr hs), fourier_str (Real.sqrt_pos.mpr hs), r, this]
  ring

/-- A bound for `m_1` gives a bound for all `m_s` with the same number. -/
lemma one_enough {p C : ℝ} (h1 : ∀ f h, Rel 1 f h → N p h ≤ C * N p f) {s : ℝ} (hs : 0 < s)
    {f h : 𝓢(ℝ, ℂ)} (r : Rel s f h) : N p h ≤ C * N p f := by
  have a0 := Real.sqrt_pos.mpr hs
  have := h1 _ _ (rel_str hs r)
  rw [str_coe, str_coe, N_stretch a0, N_stretch a0, mul_left_comm] at this
  exact le_of_mul_le_mul_left this (Real.rpow_pos_of_pos a0 _)

/-! ### The contradiction -/

lemma unbounded {e C : ℝ} (he : 0 < e) (h : ∀ s : ℝ, 0 < s → (1 + s ^ 2) ^ e ≤ C) : False := by
  have lim : Tendsto (fun s : ℝ => (1 + s ^ 2) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  obtain ⟨s, h1, h2⟩ := ((lim.eventually_gt_atTop C).and (eventually_gt_atTop 0)).exists
  exact (h s h2).not_gt h1

lemma no_bound {p : ℝ} (hp : 1 < p) (h2 : p ≠ 2) {C : ℝ} (h1 : ∀ f h, Rel 1 f h → N p h ≤ C * N p f) :
    False := by
  have p0 : 0 < p := by linarith
  have gp := N_g_pos p0
  rcases lt_or_gt_of_ne h2 with h | h
  · -- `p < 2`, with the function `g`
    refine unbounded (e := 1 / (2 * p) - 1 / 4) (C := C) ?_ fun s hs => ?_
    · rw [sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    · have := one_enough h1 hs (rel_g s)
      rw [N_Tg p0] at this
      exact le_of_mul_le_mul_right this gp
  · -- `p > 2`, with the function `T_{m_{-s}} g`
    refine unbounded (e := 1 / 4 - 1 / (2 * p)) (C := C) ?_ fun s hs => ?_
    · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    · have := one_enough h1 hs (rel_inv s)
      rw [N_Tg p0, neg_sq, ← mul_assoc] at this
      have b := le_of_mul_le_mul_right ((one_mul _).trans_le this) gp
      rw [← neg_sub (1 / (2 * p)), Real.rpow_neg (by positivity)]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr b

/-- Where the condition on the derivatives fails: `|m'(ξ)| = 2π|ξ|`, which is not at most a constant
times `1/|ξ|`. -/
theorem derivative (ξ : ℝ) : ‖deriv (m 1) ξ‖ = 2 * π * |ξ| := by
  have h : HasDerivAt (fun t : ℝ => -π * 1 * t ^ 2) (-π * 1 * (2 * ξ)) ξ := by
    simpa using (hasDerivAt_pow 2 ξ).const_mul (-π * 1)
  have := ((h.ofReal_comp).mul_const I).cexp
  rw [show deriv (m 1) ξ = _ from this.deriv, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_I,
    mul_one, norm_real, Real.norm_eq_abs]
  simp [abs_mul, abs_of_pos Real.pi_pos]; ring

/-- ana.multipliers.false-bounded.witness. The function `m(ξ) = e^(-πiξ²)` is continuous and bounded.
For no real `p > 1` with `p ≠ 2` is there a number `C` with `‖T_m f‖_p ≤ C ‖f‖_p` for all Schwartz
functions `f`. Here `T_m f` is the element `h` of `L²` whose Fourier transform is `m f̂`. -/
theorem not_bounded : Continuous (m 1) ∧ (∀ ξ, ‖m 1 ξ‖ ≤ 1) ∧ ∀ p : ℝ, 1 < p → p ≠ 2 →
    ¬ ∃ C : ℝ≥0, ∀ (f : 𝓢(ℝ, ℂ)) (h : Lp ℂ 2 (volume : Measure ℝ)),
      ⇑(𝓕 h : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] (fun ξ => m 1 ξ * 𝓕 (f : ℝ → ℂ) ξ) →
      eLpNorm h (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  refine ⟨by unfold m; fun_prop, fun ξ => (norm_exp_ofReal_mul_I _).le, ?_⟩
  rintro p hp h2 ⟨C, hC⟩
  have p0 : 0 < p := by linarith
  refine no_bound hp h2 (C := C) fun f h r => ?_
  have ae := h.coeFn_toLp (p := 2) (by norm_num) volume
  have hyp : ⇑(𝓕 (h.toLp 2 volume) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ => m 1 ξ * 𝓕 (f : ℝ → ℂ) ξ := by
    rw [SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 h).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ
    rw [hξ, ← r ξ, SchwartzMap.fourier_coe]
  have b := hC f _ hyp
  rw [eLpNorm_congr_ae ae, eLpNorm_eq p0, eLpNorm_eq p0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at b
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (by unfold N; positivity))).mp b

end
end Arche.Lessons.FourierMeans.QuadraticPhase
