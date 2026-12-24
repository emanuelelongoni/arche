import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Arche.Lessons.ExplicitFormula.Shared

/-! nt.explicit.perron: the integral of `y^s/s` along a segment, compared with a rectangle and
with the arcs of a circle. -/

open Set Filter Complex
open scoped Topology Real Interval
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Perron
open Shared

/-- The integrand `y^s/s`. -/
def f (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / s

/-- `I(y,T)`, the integral along the segment from `c-iT` to `c+iT` with `s = c+it`, `ds = i dt`. -/
def J (c T y : ℝ) : ℂ := 1 / (2 * π * I) * (I * ∫ t in (-T)..T, f y (c + t * I))

/-- The step function. -/
def δ (y : ℝ) : ℝ := if 1 < y then 1 else if y = 1 then 1/2 else 0

variable {c T y : ℝ}

lemma fDiff (hy : 0 < y) {s : ℂ} (hs : s ≠ 0) : DifferentiableAt ℂ (f y) s := by
  have : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  exact (differentiableAt_id.const_cpow (.inl this)).div differentiableAt_id hs

lemma fNorm (hy : 0 < y) (s : ℂ) : ‖f y s‖ = y ^ s.re / ‖s‖ := by
  rw [f, norm_div, norm_cpow_eq_rpow_re_of_pos hy]

/-- The residue at `0` is `1`. -/
lemma fRes (hy : 0 < y) : Tendsto (fun z => (z - 0) * f y z) (𝓝[≠] 0) (𝓝 1) := by
  have h : ContinuousAt (fun s : ℂ => (y : ℂ) ^ s) 0 :=
    (differentiableAt_id.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).continuousAt
  have t := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [cpow_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have : z ≠ 0 := hz
  simp only [f, sub_zero]
  field_simp

lemma powInt (hy : 0 < y) (h1 : y ≠ 1) (a b : ℝ) :
    ∫ x in a..b, y ^ x = (y ^ b - y ^ a) / Real.log y := by
  have l : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => y ^ x / Real.log y)]
  · ring
  · intro x _
    convert! (Real.hasStrictDerivAt_const_rpow hy x).hasDerivAt.div_const (Real.log y) using 1
    field_simp
  · exact (Continuous.intervalIntegrable (by fun_prop (disch := positivity)) _ _)

/-- A horizontal side: there `|s| ≥ T`. -/
lemma side (hy : 0 < y) (hT : 0 < T) {a b t : ℝ} (hab : a ≤ b) (ht : |t| = T) :
    ‖∫ x in a..b, f y (x + t * I)‖ ≤ (∫ x in a..b, y ^ x) / T := by
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop (disch := positivity)) _ _)
  rw [fNorm hy]
  have : T ≤ ‖(x + t * I : ℂ)‖ := by
    simpa [ht] using abs_im_le_norm (x + t * I : ℂ)
  simpa using div_le_div_of_nonneg_left (by positivity) hT this

/-- A vertical side with the real part `u`. -/
lemma far (hy : 0 < y) (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    ‖∫ t in (-T)..T, f y (u + t * I)‖ ≤ y ^ u / |u| * (2 * T) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => f y (u + t * I)) (a := -T) (b := T) (C := y ^ u / |u|) (fun t _ => by
      rw [fNorm hy]
      have : |u| ≤ ‖(u + t * I : ℂ)‖ := by simpa using abs_re_le_norm (u + t * I : ℂ)
      simpa using div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hu) this)
  rwa [show |T - -T| = 2 * T by rw [abs_of_pos] <;> linarith] at this

lemma three (p q r : ℂ) : ‖p - q + I * r‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ := by
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  simp

/-- Step 1 for `y > 1`: the rectangle with the corners `c ± iT` and `-U ± iT`, and `U → ∞`. -/
lemma leftRect (hc : 0 < c) (hT : 0 < T) (hy : 1 < y) :
    ‖I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I‖ ≤ 2 * y ^ c / (T * Real.log y) := by
  have y0 : 0 < y := by linarith
  have l : 0 < Real.log y := Real.log_pos hy
  have fin (U : ℝ) (hU : 0 < U) : ‖I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I‖ ≤
      2 * y ^ c / (T * Real.log y) + y ^ (-U) / U * (2 * T) := by
    have H := residue (f := f y) (a := -U) (b := c) (c := -T) (d := T) (by linarith) (by linarith)
      {0} (fun _ => 1) (by simp [Ro, hc, hT, hU]) (fun z _ hz => fDiff y0 (by simpa using hz))
      (by simpa using fRes y0)
    rw [rect, Finset.sum_singleton, mul_one] at H
    have e : I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I =
        (∫ x in (-U)..c, f y (x + T * I)) - (∫ x in (-U)..c, f y (x + (-T : ℝ) * I)) +
          I * (∫ t in (-T)..T, f y ((-U : ℝ) + t * I)) := by
      linear_combination H
    rw [e]
    have s1 := side y0 hT (a := -U) (b := c) (t := T) (by linarith) (abs_of_pos hT)
    have s2 := side y0 hT (a := -U) (b := c) (t := -T) (by linarith) (by simp [abs_of_pos hT])
    have s3 := far y0 hT (u := -U) (by linarith)
    rw [abs_neg, abs_of_pos hU] at s3
    have b : (∫ x in (-U)..c, y ^ x) / T ≤ y ^ c / (T * Real.log y) := by
      rw [powInt y0 hy.ne', div_div, mul_comm T]
      have := Real.rpow_nonneg y0.le (-U)
      gcongr; linarith
    calc _ ≤ _ := three _ _ _
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  have t : Tendsto (fun U : ℝ => 2 * y ^ c / (T * Real.log y) + y ^ (-U) / U * (2 * T)) atTop
      (𝓝 (2 * y ^ c / (T * Real.log y) + 0 * (2 * T))) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
    refine squeeze_zero' (g := fun U : ℝ => 1 / U) ?_ ?_ (by simpa using tendsto_inv_atTop_zero)
    · filter_upwards [eventually_gt_atTop 0] with U hU using by positivity
    · filter_upwards [eventually_gt_atTop 0] with U hU
      gcongr
      exact Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
  rw [zero_mul, add_zero] at t
  exact ge_of_tendsto t ((eventually_gt_atTop 0).mono fin)

/-- Step 1 for `y < 1`: the rectangle with the corners `c ± iT` and `U ± iT`, without a pole. -/
lemma rightRect (hc : 0 < c) (hT : 0 < T) (y0 : 0 < y) (hy : y < 1) :
    ‖I * (∫ t in (-T)..T, f y (c + t * I))‖ ≤ 2 * y ^ c / (T * |Real.log y|) := by
  have l : Real.log y < 0 := Real.log_neg y0 hy
  have fin (U : ℝ) (hU : c < U) : ‖I * (∫ t in (-T)..T, f y (c + t * I))‖ ≤
      2 * y ^ c / (T * |Real.log y|) + y ^ U / U * (2 * T) := by
    have H := residue (f := f y) (a := c) (b := U) (c := -T) (d := T) hU (by linarith)
      ∅ (fun _ => 1) (by simp) (fun z hz _ => fDiff y0 (by
        rintro rfl; exact absurd hz.1.1 (by simpa using hc))) (by simp)
    rw [rect, Finset.sum_empty, mul_zero] at H
    have e : I * (∫ t in (-T)..T, f y (c + t * I)) =
        (∫ x in c..U, f y (x + (-T : ℝ) * I)) - (∫ x in c..U, f y (x + T * I)) +
          I * (∫ t in (-T)..T, f y (U + t * I)) := by
      linear_combination -H
    rw [e]
    have s1 := side y0 hT (a := c) (b := U) (t := T) hU.le (abs_of_pos hT)
    have s2 := side y0 hT (a := c) (b := U) (t := -T) hU.le (by simp [abs_of_pos hT])
    have s3 := far y0 hT (u := U) (by linarith)
    rw [abs_of_pos (hc.trans hU)] at s3
    have b : (∫ x in c..U, y ^ x) / T ≤ y ^ c / (T * |Real.log y|) := by
      rw [powInt y0 hy.ne, div_div, mul_comm T, abs_of_neg l, ← neg_div_neg_eq, neg_sub, ← neg_mul]
      have := Real.rpow_nonneg y0.le U
      have : 0 < -Real.log y := by linarith
      gcongr; linarith
    calc _ ≤ _ := three _ _ _
      _ ≤ _ := by rw [mul_div_assoc]; linarith
  have t : Tendsto (fun U : ℝ => 2 * y ^ c / (T * |Real.log y|) + y ^ U / U * (2 * T)) atTop
      (𝓝 (2 * y ^ c / (T * |Real.log y|) + 0 * (2 * T))) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
    refine squeeze_zero' (g := fun U : ℝ => 1 / U) ?_ ?_ (by simpa using tendsto_inv_atTop_zero)
    · filter_upwards [eventually_gt_atTop 0] with U hU using by positivity
    · filter_upwards [eventually_gt_atTop 0] with U hU
      gcongr
      exact Real.rpow_le_one y0.le hy.le hU.le
  rw [zero_mul, add_zero] at t
  exact ge_of_tendsto t ((eventually_gt_atTop c).mono fin)

/-- After `1/s` is subtracted, the function is holomorphic on the plane and has a primitive. -/
lemma split (hy : 0 < y) : ∃ Q q : ℂ → ℂ, (∀ s, HasDerivAt Q (q s) s) ∧ Continuous q ∧
    ∀ s ≠ 0, f y s = 1 / s + q s := by
  let q := dslope (fun s : ℂ => (y : ℂ) ^ s) 0
  have y0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have d : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := differentiable_id.const_cpow (.inl y0)
  have dq : Differentiable ℂ q := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr d.differentiableOn)
  obtain ⟨Q, hQ⟩ := dq.isExactOn_univ
  refine ⟨Q, q, fun s => hQ s trivial, dq.continuous, fun s hs => ?_⟩
  simp only [q, dslope_of_ne _ hs, slope, sub_zero, cpow_zero, vsub_eq_sub, smul_eq_mul, f]
  field_simp
  ring

/-- The integral along an arc of the circle with the radius `r`. -/
def arc (y r α β : ℝ) : ℂ := ∫ φ in α..β, f y (r * exp (φ * I)) * (r * exp (φ * I) * I)

lemma arcDeriv (r φ : ℝ) : HasDerivAt (fun φ : ℝ => (r : ℂ) * exp (φ * I))
    (r * exp (φ * I) * I) φ := by
  simpa [mul_assoc] using (((hasDerivAt_id φ).ofReal_comp.mul_const I).cexp).const_mul (r : ℂ)

/-- Along an arc the angle grows by `β - α`. -/
lemma arcValue {r : ℝ} (hr : 0 < r) {Q q : ℂ → ℂ} (hQ : ∀ s, HasDerivAt Q (q s) s)
    (hq : Continuous q) (hs : ∀ s ≠ 0, f y s = 1 / s + q s) (α β : ℝ) :
    arc y r α β = (β - α) * I + (Q (r * exp (β * I)) - Q (r * exp (α * I))) := by
  have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have e : arc y r α β = ∫ φ in α..β, (I + q (r * exp (φ * I)) * (r * exp (φ * I) * I)) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have := exp_ne_zero (φ * I)
    simp only [hs _ (mul_ne_zero r0 this)]
    field_simp
  rw [e, intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ : ℝ => Q (r * exp (φ * I)))
      (fun φ _ => (hQ _).comp φ (arcDeriv r φ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- Along the segment the angle grows by `2θ`. -/
lemma segValue (hc : 0 < c) {Q q : ℂ → ℂ} (hQ : ∀ s, HasDerivAt Q (q s) s)
    (hq : Continuous q) (hs : ∀ s ≠ 0, f y s = 1 / s + q s) :
    I * (∫ t in (-T)..T, f y (c + t * I)) =
      2 * arg (c + T * I) * I + (Q (c + T * I) - Q (c - T * I)) := by
  have nz (t : ℝ) : (c + t * I : ℂ) ≠ 0 := fun h => hc.ne' (by simpa using congrArg re h)
  have sl (t : ℝ) : (c + t * I : ℂ) ∈ slitPlane := .inl (by simpa using hc)
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 1 / (c + t * I) + q (c + t * I))
    (fun t _ => hs _ (nz t)), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop (disch := exact nz _)) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_add,
    sideLog _ _ _ _ (fun t _ => sl t), ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Q (c + t * I))
      (fun t _ => by
        have d : HasDerivAt (fun x : ℝ => (c : ℂ) + x * I) I t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (c : ℂ)
        rw [mul_comm]; exact (hQ _).comp t d)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have cj : (c + (-T : ℝ) * I : ℂ) = (starRingEnd ℂ) (c + T * I) := by simp
  rw [cj, log_conj _ (slitPlane_arg_ne_pi (sl T))]
  have := sub_conj (log (c + T * I))
  rw [log_im] at this
  rw [this]
  simp [sub_eq_add_neg]

lemma arcBound (hy : 0 < y) {r α β : ℝ} (hr : 0 < r) (h : α ≤ β) (h2 : β - α ≤ 2 * π)
    (hb : ∀ φ ∈ Icc α β, y ^ (r * Real.cos φ) ≤ y ^ c) : ‖arc y r α β‖ ≤ y ^ c * (2 * π) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ c) fun φ hφ => ?_).trans ?_
  · rw [uIoc_of_le h] at hφ
    have n : ‖(r * exp (φ * I) : ℂ)‖ = r := by simp [norm_exp_ofReal_mul_I, abs_of_pos hr]
    rw [norm_mul, fNorm hy, norm_mul (_ * _), n]
    simp only [norm_I, mul_one, div_mul_cancel₀ _ hr.ne', re_ofReal_mul, exp_ofReal_mul_I_re]
    exact hb φ ⟨hφ.1.le, hφ.2⟩
  · rw [abs_of_nonneg (by linarith)]
    gcongr

/-- Step 2: the circle through `c ± iT`, the left arc for `y > 1` and the right one for `y < 1`. -/
lemma circle (hc : 0 < c) (hT : 0 < T) (y0 : 0 < y) :
    (1 < y → ‖I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I‖ ≤ y ^ c * (2 * π)) ∧
    (y < 1 → ‖I * (∫ t in (-T)..T, f y (c + t * I))‖ ≤ y ^ c * (2 * π)) := by
  obtain ⟨Q, q, hQ, hq, hs⟩ := split y0
  let w : ℂ := c + T * I
  let r := ‖w‖
  let θ := arg w
  have w0 : w ≠ 0 := fun h => hc.ne' (by simpa [w] using congrArg re h)
  have hr : 0 < r := norm_pos_iff.mpr w0
  have θ0 : 0 ≤ θ := arg_nonneg_iff.mpr (by simp [w, hT.le])
  have θp : θ ≤ π := arg_le_pi w
  have ew : (r : ℂ) * exp (θ * I) = c + T * I := norm_mul_exp_arg_mul_I w
  have ew' : (r : ℂ) * exp ((-θ : ℝ) * I) = c - T * I := by
    have := congrArg (starRingEnd ℂ) ew
    simpa [← exp_conj, sub_eq_add_neg] using this
  have ew2 : (r : ℂ) * exp ((2 * π - θ : ℝ) * I) = c - T * I := by
    rw [← ew']
    congr 1
    rw [show ((2 * π - θ : ℝ) : ℂ) * I = (-θ : ℝ) * I + 2 * π * I by push_cast; ring,
      exp_periodic]
  have co : r * Real.cos θ = c := by
    have := congrArg re ew
    simpa [exp_ofReal_mul_I_re] using this
  have S := segValue (T := T) hc hQ hq hs
  constructor
  · intro hy
    have A := arcValue hr hQ hq hs θ (2 * π - θ)
    rw [ew, ew2] at A
    have : I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I = -arc y r θ (2 * π - θ) := by
      rw [S, A]; push_cast; ring
    rw [this, norm_neg]
    refine arcBound y0 hr (by linarith) (by linarith) fun φ hφ => ?_
    refine Real.rpow_le_rpow_of_exponent_le hy.le ?_
    rw [← co]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rcases le_total φ π with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi θ0 h hφ.1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi θ0 (by linarith) (by linarith [hφ.2])
  · intro hy
    have A := arcValue hr hQ hq hs (-θ) θ
    rw [ew, ew'] at A
    have : I * (∫ t in (-T)..T, f y (c + t * I)) = arc y r (-θ) θ := by
      rw [S, A]; push_cast; ring
    rw [this]
    refine arcBound y0 hr (by linarith) (by linarith) fun φ hφ => ?_
    refine Real.rpow_le_rpow_of_exponent_ge y0 hy.le ?_
    rw [← co]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) θp (abs_le.mpr hφ)

/-- Step 3: `I(1,T)` is an arctangent. -/
lemma one (hc : 0 < c) (hT : 0 < T) : J c T 1 = ((1/2 - Real.arctan (c / T) / π : ℝ) : ℂ) := by
  obtain ⟨K, hK⟩ : ∃ K, K = ∫ t in (-T)..T, (1 : ℂ) / (c + t * I) := ⟨_, rfl⟩
  have nz (t : ℝ) : (c + t * I : ℂ) ≠ 0 := fun h => hc.ne' (by simpa using congrArg re h)
  have nz' (t : ℝ) : (c + (-t : ℝ) * I : ℂ) ≠ 0 := nz (-t)
  have mirror : K = ∫ t in (-T)..T, (1 : ℂ) / (c + (-t : ℝ) * I) := by
    rw [intervalIntegral.integral_comp_neg (fun t : ℝ => (1 : ℂ) / (c + t * I)), neg_neg, hK]
  have two : 2 * K = ((2 * (2 * Real.arctan (T / c)) : ℝ) : ℂ) := by
    have dv (t : ℝ) : HasDerivAt (fun t => 2 * Real.arctan (t / c)) (2 * c / (c^2 + t^2)) t := by
      convert! (((hasDerivAt_id t).div_const c).arctan).const_mul 2 using 1
      simp; field_simp
    have pos (t : ℝ) : c^2 + t^2 ≠ 0 := by positivity
    have : (∫ t in (-T)..T, 2 * c / (c^2 + t^2)) = 2 * (2 * Real.arctan (T / c)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dv t)
        (Continuous.intervalIntegrable (by fun_prop (disch := exact pos _)) _ _),
        neg_div, Real.arctan_neg]
      ring
    rw [← this, ← intervalIntegral.integral_ofReal, two_mul]
    nth_rw 2 [mirror]
    rw [hK]
    rw [← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop (disch := exact nz _)) _ _)
      (Continuous.intervalIntegrable (by fun_prop (disch := exact nz' _)) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 := nz t
    have h2 := nz' t
    have h3 : (c^2 + t^2 : ℂ) ≠ 0 := by exact_mod_cast pos t
    push_cast at h2 ⊢
    rw [div_add_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
    linear_combination (2 * c * t^2 : ℂ) * I_sq
  have e : J c T 1 = 1 / (2 * π) * K := by
    unfold J
    simp only [f, ofReal_one, one_cpow]
    have := I_ne_zero
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hK]
    field_simp
  have inv : Real.arctan (T / c) = π / 2 - Real.arctan (c / T) := by
    rw [← inv_div, Real.arctan_inv_of_pos (by positivity)]
  have K' : K = ((2 * Real.arctan (T / c) : ℝ) : ℂ) := by
    push_cast at two ⊢; linear_combination two / 2
  rw [e, K', inv]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- nt.explicit.perron.proof. The rectangle gives the bound with the logarithm, the circle the one
without it, and for `y = 1` the integral is an arctangent. -/
theorem perron (hc : 0 < c) (hT : 0 < T) :
    (∀ y : ℝ, 0 < y → y ≠ 1 → ‖J c T y - δ y‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|))) ∧
    ‖J c T 1 - 1/2‖ ≤ c / T := by
  constructor
  · intro y y0 y1
    have pp := Real.pi_pos
    have piC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have L : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one y0 y1)
    have key (z : ℂ) (h1 : ‖z‖ ≤ 2 * y ^ c / (T * |Real.log y|)) (h2 : ‖z‖ ≤ y ^ c * (2 * π)) :
        ‖1 / (2 * π * I) * z‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
      have n : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by simp [abs_of_pos pp]
      rw [norm_mul, n, mul_min_of_nonneg _ _ (Real.rpow_nonneg y0.le c), le_min_iff]
      constructor
      · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; simpa using h2
      · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        refine h1.trans ?_
        have : 0 ≤ y ^ c / (T * |Real.log y|) := by positivity
        calc 2 * y ^ c / (T * |Real.log y|) = y ^ c / (T * |Real.log y|) * 2 := by ring
          _ ≤ y ^ c / (T * |Real.log y|) * (2 * π) := by gcongr; linarith [Real.pi_gt_three]
          _ = _ := by ring
    rcases lt_or_gt_of_ne y1 with h | h
    · have : J c T y - δ y = 1 / (2 * π * I) * (I * ∫ t in (-T)..T, f y (c + t * I)) := by
        simp [J, δ, h.not_gt, h.ne]
      rw [this]
      exact key _ (rightRect hc hT y0 h) ((circle hc hT y0).2 h)
    · have : J c T y - δ y =
          1 / (2 * π * I) * (I * (∫ t in (-T)..T, f y (c + t * I)) - 2 * π * I) := by
        have := I_ne_zero
        simp only [J, δ, h, ite_true]
        rw [mul_sub]
        congr 1
        push_cast; field_simp
      rw [this]
      exact key _ (by simpa [abs_of_pos (Real.log_pos h)] using leftRect hc hT h)
        ((circle hc hT y0).1 h)
  · rw [one hc hT]
    have h : 0 < c / T := by positivity
    have a0 := Real.arctan_pos.mpr h
    have a1 : Real.arctan (c / T) < c / T := Real.arctan_lt_self h
    rw [show ((1/2 - Real.arctan (c / T) / π : ℝ) : ℂ) - 1/2 =
      ((-(Real.arctan (c / T) / π) : ℝ) : ℂ) by push_cast; ring, norm_real, norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_self a0.le (by linarith [Real.pi_gt_three])).trans a1.le

end Arche.Lessons.ExplicitFormula.Perron
