import Mathlib
import Arche.Lessons.ComplexAnalysis.Goursat

/-! The Airy integral over a vertical line: ana.asymptotics.airy.proof, step 1. -/

open MeasureTheory Complex Filter Topology Set
open scoped Real

namespace Arche.Lessons.Asymptotics.AiryLine
open ComplexAnalysis.Primitive ComplexAnalysis.Goursat
noncomputable section

/-! ### Segments and the certified theorem of Goursat -/

/-- For an entire function a segment may be replaced by two others: ana.complex.goursat. -/
lemma detour {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x y z : ℂ) :
    seg f x y + seg f y z = seg f x z := by
  have h := goursat univ isOpen_univ 0 (mem_univ _) f hf.continuous.continuousOn
    (fun w _ _ => (hf w).differentiableWithinAt) ⟨x, y, z⟩ (subset_univ _)
  change seg f x y + seg f y z + seg f z x = 0 at h
  rw [reverseSeg f x z] at h
  linear_combination h

/-- A segment on the line `p + tv`. -/
lemma onLine (f : ℂ → ℂ) (p v : ℂ) (a b : ℝ) :
    seg f (p + a*v) (p + b*v) = (∫ t in a..b, f (p + t*v)) * v := by
  have e (u : ℝ) : AffineMap.lineMap (p + a*v) (p + b*v) u = p + (((b-a)*u+a : ℝ) : ℂ)*v := by
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
    push_cast; ring
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun t : ℝ => f (p + t*v)) (b-a) a
  rw [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul] at h
  unfold seg
  simp_rw [e]
  rw [← h]
  push_cast; ring

lemma segBound {f : ℂ → ℂ} {x y : ℂ} {m : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f (AffineMap.lineMap x y t)‖ ≤ m) : ‖seg f x y‖ ≤ m * ‖y-x‖ := by
  rw [seg, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => f (AffineMap.lineMap x y t)) (a := 0) (b := 1) (C := m)
    (fun t ht => h t (by rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩))

/-! ### The integrand -/

def E (x z : ℂ) : ℂ := exp (z^3/3 - x*z)

lemma entire (x : ℂ) : Differentiable ℂ (E x) := by unfold E; fun_prop

lemma normE (c y : ℝ) (x : ℂ) :
    ‖E x (c+y*I)‖ = Real.exp (c^3/3 - c*y^2 - x.re*c + x.im*y) := by
  rw [E, norm_exp]
  congr 1
  simp [pow_succ, div_eq_mul_inv]
  ring

/-- The constant of the uniform bound. -/
def K (a b M : ℝ) : ℝ := Real.exp (b^3/3 + M*b + M^2/(2*a))

/-- ana.asymptotics.airy.proof, step 1. The bound is uniform for `c` in `[a,b]` and bounded `x`. -/
lemma bound {a b M c : ℝ} (ha : 0 < a) (hc : c ∈ Icc a b) {x : ℂ} (hx : ‖x‖ ≤ M) (y : ℝ) :
    ‖E x (c+y*I)‖ ≤ K a b M * Real.exp (-(a/2)*y^2) := by
  rw [normE, K, ← Real.exp_add, Real.exp_le_exp]
  have c0 : 0 ≤ c := ha.le.trans hc.1
  have h1 : c^3 ≤ b^3 := pow_le_pow_left₀ c0 hc.2 3
  have h2 : a*y^2 ≤ c*y^2 := mul_le_mul_of_nonneg_right hc.1 (sq_nonneg y)
  have M0 : 0 ≤ M := (norm_nonneg x).trans hx
  have h3 : -(x.re*c) ≤ M*b := by
    have : -x.re ≤ M := (neg_le_abs _).trans ((abs_re_le_norm x).trans hx)
    calc -(x.re*c) = -x.re*c := by ring
      _ ≤ M*c := mul_le_mul_of_nonneg_right this c0
      _ ≤ M*b := mul_le_mul_of_nonneg_left hc.2 M0
  have h4 : x.im*y ≤ M*|y| := by
    calc x.im*y ≤ |x.im*y| := le_abs_self _
      _ = |x.im| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((abs_im_le_norm x).trans hx) (abs_nonneg y)
  have h5 : M*|y| ≤ a/2*y^2 + M^2/(2*a) := by
    have : 0 ≤ (a*|y|-M)^2/(2*a) := by positivity
    have e : (a*|y|-M)^2/(2*a) = a/2*y^2 + M^2/(2*a) - M*|y| := by
      rw [← sq_abs y]; field_simp; ring
    linarith
  linarith

/-- An integrable bound that also covers two factors `z`. -/
def D (a b M y : ℝ) : ℝ := (2*(1+b)^2 + 2*y^2) * (K a b M * Real.exp (-(a/2)*y^2))

lemma D_int {a : ℝ} (ha : 0 < a) (b M : ℝ) : Integrable (D a b M) := by
  have h0 := integrable_exp_neg_mul_sq (half_pos ha)
  have h2 : Integrable (fun y : ℝ => y^2 * Real.exp (-(a/2)*y^2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq (half_pos ha) (by norm_num : (-1:ℝ) < 2)
  refine ((h0.const_mul (2*(1+b)^2*K a b M)).add (h2.const_mul (2*K a b M))).congr ?_
  filter_upwards with y
  simp only [D, Pi.add_apply]; ring

lemma powers {a b M c : ℝ} (ha : 0 < a) (hc : c ∈ Icc a b) {x : ℂ} (hx : ‖x‖ ≤ M) (y : ℝ)
    {j : ℕ} (hj : j ≤ 2) : ‖(c+y*I : ℂ)^j * E x (c+y*I)‖ ≤ D a b M y := by
  rw [norm_mul, D]
  have c0 : 0 ≤ c := ha.le.trans hc.1
  have hz : ‖(c+y*I : ℂ)‖ ≤ 1+b+|y| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg c0, Real.norm_eq_abs]
    linarith [hc.2]
  have q : 1 ≤ 1+b+|y| := by linarith [abs_nonneg y, hc.2]
  refine mul_le_mul ?_ (bound ha hc hx y) (norm_nonneg _) (by positivity)
  rw [norm_pow]
  calc _ ≤ (1+b+|y|)^j := pow_le_pow_left₀ (norm_nonneg _) hz j
    _ ≤ (1+b+|y|)^2 := pow_le_pow_right₀ q hj
    _ ≤ _ := by rw [← sq_abs y]; nlinarith [sq_nonneg (1+b-|y|)]

lemma contE (c : ℝ) (x : ℂ) (j : ℕ) : Continuous fun y : ℝ => (c+y*I : ℂ)^j * E x (c+y*I) := by
  unfold E; fun_prop

lemma integrable {c : ℝ} (hc : 0 < c) (x : ℂ) {j : ℕ} (hj : j ≤ 2) :
    Integrable fun y : ℝ => (c+y*I : ℂ)^j * E x (c+y*I) :=
  (D_int hc c ‖x‖).mono' (contE c x j).aestronglyMeasurable
    (Eventually.of_forall fun y => powers hc ⟨le_rfl, le_rfl⟩ le_rfl y hj)

/-- Absolute convergence. -/
theorem converges {c : ℝ} (hc : 0 < c) (x : ℂ) : Integrable fun y : ℝ => E x (c+y*I) := by
  simpa using integrable hc x (Nat.zero_le 2)

/-! ### The value does not depend on the line -/

/-- The integral over the line with the real part `c`. -/
def line (c : ℝ) (x : ℂ) : ℂ := 1/(2*π*I) * ((∫ y : ℝ, E x (c+y*I)) * I)

lemma decay {A b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => A * Real.exp (-b*R^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => -b*R^2) atTop atBot :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb)
  simpa using (Real.tendsto_exp_atBot.comp h).const_mul A

lemma horizontal {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (x : ℂ) (R : ℝ) :
    ‖seg (E x) (c+R*I) (d+R*I)‖ ≤ K c d ‖x‖ * Real.exp (-(c/2)*R^2) * (d-c) := by
  have e : ‖(d+R*I : ℂ)-(c+R*I)‖ = d-c := by
    rw [show (d+R*I : ℂ)-(c+R*I) = ((d-c : ℝ):ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [← e]
  apply segBound
  intro t ht
  have : (AffineMap.lineMap (c+R*I : ℂ) (d+R*I) t : ℂ) = ((c+t*(d-c) : ℝ) : ℂ)+R*I := by
    simp only [AffineMap.lineMap_apply_module, Complex.real_smul]; push_cast; ring
  rw [this]
  exact bound hc ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ le_rfl R

/-- ana.asymptotics.airy.proof, step 1. The rectangle between two vertical lines. -/
theorem shift {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (x : ℂ) : line c x = line d x := by
  have hd := hc.trans_le hcd
  have up (c : ℝ) (R : ℝ) : seg (E x) (c+(-R:ℝ)*I) (c+R*I) = (∫ y in (-R)..R, E x (c+y*I)) * I :=
    onLine (E x) c I (-R) R
  have lim (c : ℝ) (hc : 0 < c) : Tendsto (fun R : ℝ => seg (E x) (c+(-R:ℝ)*I) (c+R*I)) atTop
      (𝓝 ((∫ y : ℝ, E x (c+y*I)) * I)) := by
    simp_rw [up]
    exact (intervalIntegral_tendsto_integral (converges hc x) tendsto_neg_atTop_atBot
      tendsto_id).mul_const I
  have bd := (decay (A := K c d ‖x‖) (half_pos hc)).mul_const (d-c)
  rw [zero_mul] at bd
  have top : Tendsto (fun R : ℝ => seg (E x) (c+R*I) (d+R*I)) atTop (𝓝 0) :=
    squeeze_zero_norm (horizontal hc hcd x) bd
  have bot : Tendsto (fun R : ℝ => seg (E x) (c+(-R:ℝ)*I) (d+(-R:ℝ)*I)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => by simpa using horizontal hc hcd x (-R)) bd
  have rect (R : ℝ) : seg (E x) (c+(-R:ℝ)*I) (c+R*I) + seg (E x) (c+R*I) (d+R*I) =
      seg (E x) (c+(-R:ℝ)*I) (d+(-R:ℝ)*I) + seg (E x) (d+(-R:ℝ)*I) (d+R*I) := by
    rw [detour (entire x), detour (entire x)]
  have l := (lim c hc).add top
  simp_rw [rect] at l
  have e := tendsto_nhds_unique l (bot.add (lim d hd))
  rw [add_zero, zero_add] at e
  rw [line, line, e]

/-- The Airy function. -/
def Ai (x : ℂ) : ℂ := line 1 x

theorem independent {c : ℝ} (hc : 0 < c) (x : ℂ) : line c x = Ai x := by
  rcases le_total c 1 with h|h
  · exact shift hc h x
  · exact (shift one_pos h x).symm

/-! ### The equation -/

def moment (j : ℕ) (x : ℂ) : ℂ := ∫ y : ℝ, (((1:ℝ):ℂ)+y*I)^j * E x ((1:ℝ)+y*I)

/-- Differentiation under the integral. -/
lemma derive {j : ℕ} (hj : j ≤ 1) (x : ℂ) : HasDerivAt (moment j) (-moment (j+1) x) x := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x (y : ℝ) => (((1:ℝ):ℂ)+y*I)^j * E x ((1:ℝ)+y*I))
    (F' := fun x (y : ℝ) => -((((1:ℝ):ℂ)+y*I)^(j+1) * E x ((1:ℝ)+y*I)))
    (bound := D 1 1 (‖x‖+1)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z => (contE 1 z j).aestronglyMeasurable)
    (integrable one_pos x (by omega)) (contE 1 x (j+1)).neg.aestronglyMeasurable
    (Eventually.of_forall fun y z hz => ?_) (D_int one_pos _ _)
    (Eventually.of_forall fun y z _ => ?_)).2
  · rw [integral_neg] at h; exact h
  · rw [norm_neg]
    refine powers one_pos ⟨le_rfl, le_rfl⟩ ?_ y (by omega)
    have := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm] at this
    linarith [Metric.mem_ball.mp hz]
  · have k := (((hasDerivAt_id' z).mul_const (((1:ℝ):ℂ)+y*I)).const_sub
      ((((1:ℝ):ℂ)+y*I)^3/3)).cexp.const_mul ((((1:ℝ):ℂ)+y*I)^j)
    refine k.congr_deriv ?_
    rw [E]; ring

/-- The integral of the derivative of the integrand is zero. -/
lemma total (x : ℂ) : moment 2 x = x * moment 0 x := by
  have der (y : ℝ) : HasDerivAt (fun y : ℝ => E x ((1:ℝ)+y*I))
      (I * ((((1:ℝ):ℂ)+y*I)^2 * E x ((1:ℝ)+y*I) - x * ((((1:ℝ):ℂ)+y*I)^0 * E x ((1:ℝ)+y*I)))) y := by
    have hz : HasDerivAt (fun y : ℝ => ((1:ℝ):ℂ)+y*I) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add ((1:ℝ):ℂ)
    have k := (((hz.pow 3).div_const 3).sub (hz.const_mul x)).cexp
    refine k.congr_deriv ?_
    simp only [E, Pi.pow_apply, Pi.sub_apply]; push_cast; ring
  have i2 := integrable one_pos x (le_refl 2)
  have i0 := (integrable one_pos x (Nat.zero_le 2)).const_mul x
  have bd := decay (A := K 1 1 ‖x‖) (half_pos one_pos)
  have lim : Tendsto (fun y : ℝ => E x ((1:ℝ)+y*I)) atTop (𝓝 0) :=
    squeeze_zero_norm (bound one_pos ⟨le_rfl, le_rfl⟩ le_rfl) bd
  have lim' : Tendsto (fun y : ℝ => E x ((1:ℝ)+y*I)) atBot (𝓝 0) :=
    squeeze_zero_norm (bound one_pos ⟨le_rfl, le_rfl⟩ le_rfl) (by
      simpa [Function.comp_def] using bd.comp tendsto_neg_atBot_atTop)
  have h := integral_of_hasDerivAt_of_tendsto der ((i2.sub i0).const_mul I) lim' lim
  rw [sub_zero, integral_const_mul, integral_sub i2 i0, integral_const_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left I_ne_zero)

/-- ana.asymptotics.airy.proof, step 1. The function is entire and solves the equation. -/
theorem equation (x : ℂ) : DifferentiableAt ℂ Ai x ∧ HasDerivAt (deriv Ai) (x * Ai x) x := by
  have e (x : ℂ) : Ai x = 1/(2*π*I)*I * moment 0 x := by
    simp only [Ai, line, moment, pow_zero, one_mul]; ring
  have d1 (x : ℂ) : HasDerivAt Ai (1/(2*π*I)*I * -moment 1 x) x := by
    rw [funext e]; exact (derive (by omega) x).const_mul _
  refine ⟨(d1 x).differentiableAt, ?_⟩
  rw [show deriv Ai = fun x => 1/(2*π*I)*I * -moment 1 x from funext fun x => (d1 x).deriv]
  refine ((derive le_rfl x).neg.const_mul _).congr_deriv ?_
  rw [neg_neg, total, e]; ring

end
end Arche.Lessons.Asymptotics.AiryLine
