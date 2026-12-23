import Arche.Lessons.Distributions.Constant
import Arche.Lessons.Distributions.FundamentalLine
import Arche.Lessons.Distributions.Rules
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Higher
open Arche.Lessons.Distributions.FundamentalLine
namespace Arche.Lessons.Distributions.Spring

/-!
# A blow to a spring

The frequency `ω` of the text is called `κ` here, because `ω` is a notation of Mathlib.
-/

/-- The distributions on `ℝ`. -/
abbrev DistrR := Distr (⊤ : Opens ℝ)

/-- `P(∂)T = T'' + κ²T`. -/
noncomputable def P (κ : ℝ) (T : DistrR) : DistrR := dD 0 (dD 0 T) + (κ ^ 2 : ℂ) • T

/-- The coefficients of `∂² + κ²`. -/
def coef (κ : ℝ) (k : ℕ) : ℂ := if k = 0 then κ ^ 2 else if k = 2 then 1 else 0

lemma DD_line (k : ℕ) (T : DistrR) : DD (fun _ : Fin 1 => k) T = (dD 0)^[k] T := by
  have : word (fun _ : Fin 1 => k) = List.replicate k 0 := by simp [word, List.finRange_succ]
  rw [DD, this]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldr_cons, Function.iterate_succ_apply',
      ih (by simp [word, List.finRange_succ])]

lemma opD_eq (κ : ℝ) (T : DistrR) : opD 2 (fun α : Fin 1 → ℕ => coef κ (α 0)) T = P κ T := by
  have h (α : {α : Fin 1 → ℕ // order α ≤ 2}) : coef κ (α.1 0) • DD α.1 T =
      coef κ (α.1 0) • (dD 0)^[α.1 0] T := by
    rw [← DD_line]; congr 2; ext i; rw [Subsingleton.elim i 0]
  rw [opD, Finset.sum_congr rfl fun α _ => h α, sum_line 2 fun k => coef κ k • (dD 0)^[k] T]
  simp [Finset.sum_range_succ, coef, P, add_comm]

lemma opF_eq (κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : opF 2 (fun α : Fin 1 → ℕ => coef κ (α 0)) f x =
    deriv (deriv f) x + κ ^ 2 * f x := by
  simp only [opF, D_line]
  rw [sum_line 2 fun k => coef κ k * iteratedDeriv k f x]
  simp [Finset.sum_range_succ, coef, iteratedDeriv_succ, add_comm]

/-! ### Step 1 -/

/-- The function `v(x) = sin(κx)/κ`. -/
noncomputable def v (κ x : ℝ) : ℂ := ((Real.sin (κ * x) / κ : ℝ) : ℂ)

/-- `E(x) = sin(κx)/κ` for `x > 0` and `E(x) = 0` for `x ≤ 0`. -/
noncomputable def impulse (κ x : ℝ) : ℂ := if 0 < x then ((Real.sin (κ * x) / κ : ℝ) : ℂ) else 0

lemma cos_deriv (κ x : ℝ) : HasDerivAt (fun x => ((Real.cos (κ * x) : ℝ) : ℂ))
    (((-κ * Real.sin (κ * x) : ℝ) : ℂ)) x := by
  have := (((hasDerivAt_id' x).const_mul κ).cos).ofReal_comp
  convert this using 1; simp; ring

lemma sin_deriv (κ x : ℝ) : HasDerivAt (fun x => ((Real.sin (κ * x) : ℝ) : ℂ))
    (((κ * Real.cos (κ * x) : ℝ) : ℂ)) x := by
  have := (((hasDerivAt_id' x).const_mul κ).sin).ofReal_comp
  convert this using 1; simp; ring

lemma cos_smooth (κ : ℝ) : ContDiff ℝ ∞ fun x => ((Real.cos (κ * x) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

lemma sin_smooth (κ : ℝ) : ContDiff ℝ ∞ fun x => ((Real.sin (κ * x) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

lemma v_smooth (κ : ℝ) : ContDiff ℝ ∞ (v κ) := by
  have : v κ = fun x => ((Real.sin (κ * x) : ℝ) : ℂ) / κ := by ext x; simp [v]
  rw [this]; exact (sin_smooth κ).div_const _

variable {κ : ℝ} (hκ : 0 < κ)

include hκ in
lemma v_deriv : deriv (v κ) = fun x => ((Real.cos (κ * x) : ℝ) : ℂ) := by
  ext x
  have h := (sin_deriv κ x).div_const (κ : ℂ)
  have e : v κ = fun x => ((Real.sin (κ * x) : ℝ) : ℂ) / κ := by ext x; simp [v]
  rw [e, h.deriv]
  have : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  push_cast; field_simp

lemma impulse_eq (κ : ℝ) : impulse κ = cut (v κ) := by
  ext x; simp [impulse, cut, indicator, v]

lemma impulse_locInt (κ : ℝ) : LocInt (⊤ : Opens ℝ) (impulse κ) := by
  rw [impulse_eq]; exact cut_locInt (v_smooth κ).continuous

include hκ in
/-- `E'' + κ²E = δ`, by part (b) of `ana.distributions.fundamental`. -/
theorem impulse_fundamental : P κ (ofFun (impulse κ) (impulse_locInt κ)) = delta 0 := by
  have h2 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h := ordinary (m := 2) (by norm_num) (coef κ) (by simp [coef]) (v := v κ)
    (contDiff_infty.1 (v_smooth κ) 2) (fun x => ?_) (fun j hj => ?_) ?_
  · rw [IsFundamental, opD_eq] at h
    simp only [← impulse_eq] at h
    exact h
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, coef, iteratedDeriv_succ,
      iteratedDeriv_zero, v_deriv hκ, (cos_deriv κ x).deriv]
    simp [v]; field_simp; ring
  · obtain rfl : j = 0 := by omega
    simp [v]
  · simp [iteratedDeriv_succ, v_deriv hκ, coef]

/-- The motion `u(x) = 1/κ ∫_{-∞}^x sin(κ(x - t)) f(t) dt`. -/
noncomputable def motion (κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  1 / κ * ∫ t in Iic x, (Real.sin (κ * (x - t)) : ℂ) * f t

/-- The substitution `t = x - y` in part (a) of `ana.distributions.fundamental`. -/
lemma motion_eq (κ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ∫ y, impulse κ y * f (x - y) = motion κ f x := by
  rw [motion, integral_Iic_eq_integral_Iio, ← integral_const_mul,
    ← integral_indicator measurableSet_Iio, ← integral_sub_left_eq_self _ volume x]
  congr 1; ext t
  rw [sub_sub_cancel]
  by_cases ht : t < x
  · rw [indicator_of_mem (show t ∈ Iio x from ht), impulse, ite_eq_left (sub_pos.2 ht)]
    push_cast; ring
  · rw [indicator_of_notMem (show t ∉ Iio x from ht), impulse,
      ite_eq_right (fun h => ht (sub_pos.1 h)), zero_mul]

include hκ in
/-- Step 1. The motion is smooth, solves `u'' + κ²u = f`, and is `0` before `f` begins to act. -/
theorem motion_solves (f : Test (⊤ : Opens ℝ)) :
    ContDiff ℝ ∞ (motion κ f) ∧ (∀ x, deriv (deriv (motion κ f)) x + κ ^ 2 * motion κ f x = f x) ∧
      ∀ a, (∀ t ≤ a, f t = 0) → ∀ x ≤ a, motion κ f x = 0 := by
  have h := average 2 (fun α : Fin 1 → ℕ => coef κ (α 0)) (impulse_locInt κ)
    (by rw [IsFundamental, opD_eq]; exact impulse_fundamental hκ) f
  simp only [opF_eq, motion_eq] at h
  refine ⟨h.1, h.2, fun a ha x hx => ?_⟩
  rw [motion, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro t ht
  rw [ha t (le_trans ht hx), mul_zero]

/-! ### Step 2 -/

/-- The distribution of a smooth function on `ℝ`. -/
noncomputable def fn (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) : DistrR :=
  ofFun g (locInt_of_continuousOn hg.continuous.continuousOn)

lemma fn_apply {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (φ : Test (⊤ : Opens ℝ)) :
    fn g hg φ = ∫ x, g x * φ x := ofFun_eq _ _ _

lemma dD_fn {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    dD 0 (fn g hg) = fn (deriv g) (contDiff_infty_iff_deriv.1 hg).2 := by
  have h := Rules.partial_integration (U := (⊤ : Opens ℝ)) (f := g)
    (hg.of_le (by exact_mod_cast le_top)).contDiffOn 0
  ext φ
  have h1 := congrArg (fun T : DistrR => T φ) h
  simp only [ofFun_eq, pd_line] at h1
  rw [fn_apply, ← h1]; rfl

/-- `e_c(x) = e^{icx}`. -/
noncomputable def ex (c x : ℝ) : ℂ := Complex.exp (c * x * Complex.I)

lemma ex_deriv (c x : ℝ) : HasDerivAt (ex c) (c * Complex.I * ex c x) x := by
  have h : HasDerivAt (fun x : ℝ => (c : ℂ) * x * Complex.I) (c * 1 * Complex.I) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (c : ℂ)).mul_const _
  have h' : HasDerivAt (ex c) (Complex.exp (c * x * Complex.I) * (c * 1 * Complex.I)) x := h.cexp
  rwa [mul_one, mul_comm] at h'

lemma ex_smooth (c : ℝ) : ContDiff ℝ ∞ (ex c) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

lemma ex_mul (b c x : ℝ) : ex b x * ex c x = ex (b + c) x := by
  rw [ex, ex, ← Complex.exp_add, ex]; congr 1; push_cast; ring

/-- The product `e_c T`. -/
noncomputable def times (c : ℝ) (T : DistrR) : DistrR := mD (ex c) (ex_smooth c).contDiffOn T

lemma times_apply (c : ℝ) (T : DistrR) (φ : Test (⊤ : Opens ℝ)) :
    times c T φ = T (mT (ex c) (ex_smooth c).contDiffOn φ) := rfl

lemma times_times (b c : ℝ) (T : DistrR) : times b (times c T) = times (b + c) T := by
  ext φ
  rw [times_apply, times_apply, times_apply]
  refine congrArg T (Test.ext fun x => ?_)
  rw [mT_apply, mT_apply, mT_apply, ← mul_assoc, ex_mul, add_comm c b]

lemma times_zero (T : DistrR) : times 0 T = T := by
  ext φ
  rw [times_apply]
  congr 1; ext x; simp [ex]

lemma times_fn (c : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    times c (fn g hg) = fn (fun x => ex c x * g x) ((ex_smooth c).mul hg) := by
  ext φ
  rw [times_apply, fn_apply, fn_apply]
  congr 1; ext x; rw [mT_apply]; ring

/-- `(e_c T)' = e_c (T' + icT)`. -/
lemma dD_times (c : ℝ) (T : DistrR) :
    dD 0 (times c T) = times c (dD 0 T + (c * Complex.I) • T) := by
  rw [times, Rules.product]
  ext φ
  change T (mT _ _ φ) + dD 0 T (mT _ _ φ) = dD 0 T (mT _ _ φ) + c * Complex.I * T (mT _ _ φ)
  rw [← smul_eq_mul (a := (c * Complex.I : ℂ)), ← map_smul, add_comm]
  congr 2
  ext x
  rw [mT_apply, pd_line, (ex_deriv c x).deriv, Test.smul_apply, mT_apply]; ring

/-- `ana.distributions.constant`: a distribution with the derivative `0` is a constant function. -/
lemma const_of_deriv {T : DistrR} (h : dD 0 T = 0) : ∃ c : ℂ, T = fn (fun _ => c) contDiff_const := by
  obtain ⟨c, hc⟩ := (Constant.constant (⊤ : Opens ℝ) (by
    simpa using ordConnected_univ)).1 T h
  refine ⟨c, Distr.ext fun φ => ?_⟩
  rw [hc, fn_apply, integral_const_mul]; simp

/-- A linear combination `a cos κx + b sin κx`. -/
noncomputable def free (κ : ℝ) (a b : ℂ) (x : ℝ) : ℂ :=
  a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)

lemma free_smooth (κ : ℝ) (a b : ℂ) : ContDiff ℝ ∞ (free κ a b) :=
  (contDiff_const.mul (cos_smooth κ)).add (contDiff_const.mul (sin_smooth κ))

lemma free_deriv (κ : ℝ) (a b : ℂ) : deriv (free κ a b) = free κ (κ * b) (-κ * a) := by
  ext x
  refine (((cos_deriv κ x).const_mul a).add ((sin_deriv κ x).const_mul b)).deriv.trans ?_
  simp only [free]; push_cast; ring

/-- The free motions satisfy the equation without a force. -/
lemma P_free (κ : ℝ) (a b : ℂ) : P κ (fn _ (free_smooth κ a b)) = 0 := by
  ext φ
  rw [P, dD_fn, Distr.add_apply, Distr.smul_apply, dD_fn, fn_apply, fn_apply, ← integral_const_mul,
    ← integral_add]
  · refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    simp only [free_deriv, free, Pi.zero_apply]; ring
  · simp only [free_deriv]
    exact integrable_mul (free_smooth κ _ _).continuous φ.smooth.continuous φ.compact
  · exact (integrable_mul (free_smooth κ _ _).continuous φ.smooth.continuous φ.compact).const_mul _

include hκ in
/-- Step 2. A distribution `S` with `S'' + κ²S = 0` is `a cos κx + b sin κx`. -/
theorem free_of_P {S : DistrR} (hS : P κ S = 0) : ∃ a b : ℂ, S = fn _ (free_smooth κ a b) := by
  have h0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  -- `Q = (∂ + iκ)S`, and `(e^{-iκx} Q)' = e^{-iκx} (∂ - iκ)Q = 0`.
  let Q : DistrR := dD 0 S + (κ * Complex.I) • S
  have hQ : dD 0 (times (-κ) Q) = 0 := by
    have : dD 0 Q + (((-κ : ℝ) : ℂ) * Complex.I) • Q = P κ S := by
      simp only [Q, P, map_add, map_smul, smul_add, smul_smul]
      have : ((-κ : ℝ) : ℂ) * Complex.I * (κ * Complex.I) = κ ^ 2 := by
        push_cast; linear_combination (-(κ : ℂ) ^ 2) * Complex.I_mul_I
      rw [this]; push_cast; module
    rw [dD_times, this, hS]; exact map_zero _
  -- So `Q = c e^{iκx}`.
  obtain ⟨c, hc⟩ := const_of_deriv hQ
  have hQ' : Q = times κ (fn (fun _ => c) contDiff_const) := by
    rw [← hc, times_times, add_neg_cancel, times_zero]
  -- `R = e^{iκx} S` has the derivative `c e^{2iκx}`, as `c/(2iκ) e^{2iκx}`.
  let g (x : ℝ) : ℂ := c / (2 * Complex.I * κ) * ex (κ + κ) x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (ex_smooth _)
  have hR : dD 0 (times κ S - fn g hg) = 0 := by
    rw [map_sub, dD_times, dD_fn, show dD 0 S + (κ * Complex.I) • S = Q from rfl, hQ', times_times,
      times_fn, sub_eq_zero]
    ext φ
    rw [fn_apply, fn_apply]
    congr 1; ext x
    rw [((ex_deriv (κ + κ) x).const_mul (c / (2 * Complex.I * κ))).deriv]
    push_cast
    field_simp [Complex.I_ne_zero]
    ring
  obtain ⟨c', hc'⟩ := const_of_deriv hR
  have hS' : S = times (-κ) (fn (fun _ => c') contDiff_const + fn g hg) := by
    rw [← hc', sub_add_cancel, times_times, neg_add_cancel, times_zero]
  refine ⟨c / (2 * Complex.I * κ) + c', Complex.I * (c / (2 * Complex.I * κ) - c'), ?_⟩
  have euler (r x : ℝ) : ex r x = Real.cos (r * x) + Real.sin (r * x) * Complex.I := by
    rw [ex, ← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hS', times, map_add]
  change times (-κ) _ + times (-κ) _ = _
  rw [times_fn, times_fn]
  ext φ
  rw [Distr.add_apply, fn_apply, fn_apply, fn_apply, ← integral_add]
  · congr 1; ext x
    have e : ex (-κ) x * g x = c / (2 * Complex.I * κ) * ex κ x := by
      rw [mul_left_comm, ex_mul]; congr 2; ring
    rw [e, euler, euler, free, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  · exact integrable_mul ((ex_smooth _).continuous.mul continuous_const) φ.smooth.continuous φ.compact
  · exact integrable_mul ((ex_smooth _).continuous.mul hg.continuous) φ.smooth.continuous φ.compact

/-- `x.ana.distributions.spring.solution`. Let `κ > 0`, let `E(x) = sin(κx)/κ` for `x > 0` and
`E(x) = 0` for `x ≤ 0`. Then `E'' + κ²E = δ`. For a test function `f` the function
`u(x) = 1/κ ∫_{-∞}^x sin(κ(x - t)) f(t) dt` is smooth with `u'' + κ²u = f`, and `u(x) = 0` for `x ≤ a`
if `f(t) = 0` for `t ≤ a`. The fundamental solutions are the `E + a cos κx + b sin κx`. -/
theorem spring (hκ : 0 < κ) :
    P κ (ofFun (impulse κ) (impulse_locInt κ)) = delta 0 ∧
    (∀ f : Test (⊤ : Opens ℝ), ContDiff ℝ ∞ (motion κ f) ∧
      (∀ x, deriv (deriv (motion κ f)) x + κ ^ 2 * motion κ f x = f x) ∧
      ∀ a, (∀ t ≤ a, f t = 0) → ∀ x ≤ a, motion κ f x = 0) ∧
    ∀ S : DistrR, P κ S = delta 0 ↔ ∃ a b : ℂ, S = ofFun (impulse κ) (impulse_locInt κ) +
      fn (fun x => a * (Real.cos (κ * x) : ℂ) + b * (Real.sin (κ * x) : ℂ)) (free_smooth κ a b) := by
  have hE := impulse_fundamental hκ
  have add (S T : DistrR) : P κ (S + T) = P κ S + P κ T := by
    simp only [P, map_add, smul_add]; abel
  refine ⟨hE, motion_solves hκ, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · -- The difference of two fundamental solutions.
    obtain ⟨a, b, h⟩ := free_of_P hκ (S := S - ofFun (impulse κ) (impulse_locInt κ)) <| by
      have := add (S - ofFun (impulse κ) (impulse_locInt κ)) (ofFun (impulse κ) (impulse_locInt κ))
      rw [sub_add_cancel, hS, hE] at this
      exact left_eq_add.1 (this.trans (add_comm _ _))
    exact ⟨a, b, by rw [show S = _ + (S - ofFun (impulse κ) (impulse_locInt κ)) from
      (add_sub_cancel _ _).symm, h]; rfl⟩
  · rintro ⟨a, b, rfl⟩
    rw [add, hE]
    exact (congrArg (_ + ·) (P_free κ a b)).trans (add_zero _)

end Arche.Lessons.Distributions.Spring
