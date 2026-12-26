import Arche.Lessons.Next.N10Roads.Periodic

namespace Arche.Lessons.Next.N10Roads.ThreeDrivers
open Set SharedA Real Filter
open Arche.Lessons.Curves.Curvature (U unit)

/-- A road from `0` in the direction `(1,0)` with the curvature `cos s + c`. -/
def Driver (c : ℝ) (γ : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  Road univ γ θ (fun s => cos s + c) ∧ γ 0 = 0 ∧ U (θ 0) = 1

variable {γ : ℝ → ℂ} {θ : ℝ → ℝ} {c : ℝ}

/-! ### Values of the sine and the cosine -/

lemma up {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f' x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x).deriv]; exact hf x (interior_subset hx))
  simpa [h0] using hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx

lemma mon (n : ℕ) (a x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1) * a)) (x ^ n / a) x := by
  convert (hasDerivAt_pow (n + 1) x).div_const ((n + 1) * a) using 1
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [show n + 1 - 1 = n from rfl]
  push_cast
  rw [mul_div_mul_left _ _ this]

lemma taylor (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x ∧
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x ∧
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have m1 (x : ℝ) : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
  have m2 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    convert mon 1 1 x using 1 <;> norm_num
  have m3 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
    convert mon 2 2 x using 1; norm_num
  have m4 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (x ^ 3 / 6) x := by
    convert mon 3 6 x using 1; norm_num
  have m5 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 5 / 120) (x ^ 4 / 24) x := by
    convert mon 4 24 x using 1; norm_num
  have m6 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 6 / 720) (x ^ 5 / 120) x := by
    convert mon 5 120 x using 1; norm_num
  have m7 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 7 / 5040) (x ^ 6 / 720) x := by
    convert mon 6 720 x using 1; norm_num
  have m8 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 8 / 40320) (x ^ 7 / 5040) x := by
    convert mon 7 5040 x using 1; norm_num
  have m9 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 9 / 362880) (x ^ 8 / 40320) x := by
    convert mon 8 40320 x using 1; norm_num
  have dc (x : ℝ) : HasDerivAt (fun x => -cos x) (sin x) x := by
    have := (hasDerivAt_cos x).neg
    rw [neg_neg] at this
    exact this
  have ds (x : ℝ) : HasDerivAt (fun x => -sin x) (-cos x) x := (hasDerivAt_sin x).neg
  have s1 := up (by simp) (fun x => (m1 x).add (ds x)) fun x _ => by
    linarith [cos_le_one x]
  simp only [Pi.add_apply] at s1
  have c2 := up (by simp) (fun x => ((m2 x).sub_const 1).sub (dc x)) fun x hx => by
    linarith [s1 x hx]
  simp only [Pi.sub_apply] at c2
  have s3 := up (by simp) (fun x => ((m3 x).sub (m1 x)).sub (ds x)) fun x hx => by
    linarith [c2 x hx]
  simp only [Pi.sub_apply] at s3
  have c4 := up (by simp) (fun x => (((m4 x).sub (m2 x)).add_const 1).add (dc x)) fun x hx => by
    linarith [s3 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at c4
  have s5 := up (by simp) (fun x => (((m5 x).sub (m3 x)).add (m1 x)).add (ds x)) fun x hx => by
    linarith [c4 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at s5
  have c6 := up (by simp) (fun x => ((((m6 x).sub (m4 x)).add (m2 x)).sub_const 1).sub (dc x))
    fun x hx => by linarith [s5 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at c6
  have s7 := up (by simp) (fun x => ((((m7 x).sub (m5 x)).add (m3 x)).sub (m1 x)).sub (ds x))
    fun x hx => by linarith [c6 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at s7
  have c8 := up (by simp) (fun x => (((((m8 x).sub (m6 x)).add (m4 x)).sub (m2 x)).add_const
    1).add (dc x)) fun x hx => by linarith [s7 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at c8
  have s9 := up (by simp) (fun x => (((((m9 x).sub (m7 x)).add (m5 x)).sub (m3 x)).add
    (m1 x)).add (ds x)) fun x hx => by linarith [c8 x hx]
  simp only [Pi.add_apply, Pi.sub_apply] at s9
  exact ⟨by linarith [c4 x hx], by linarith [c6 x hx], by linarith [s7 x hx],
    by linarith [s9 x hx]⟩

lemma cos_bounds (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := taylor |x| (abs_nonneg x)
  rw [cos_abs, Even.pow_abs (by decide), Even.pow_abs (by decide), Even.pow_abs (by decide)] at h
  exact ⟨h.1, h.2.1⟩

lemma sin_bounds (x : ℝ) :
    x ^ 2 - x ^ 4 / 6 + x ^ 6 / 120 - x ^ 8 / 5040 ≤ x * sin x ∧
    x * sin x ≤ x ^ 2 - x ^ 4 / 6 + x ^ 6 / 120 - x ^ 8 / 5040 + x ^ 10 / 362880 := by
  wlog hx : 0 ≤ x with H
  · have := H (-x) (by linarith)
    rwa [sin_neg, neg_mul_neg, Even.neg_pow (by decide), Even.neg_pow (by decide),
      Even.neg_pow (by decide), Even.neg_pow (by decide), Even.neg_pow (by decide)] at this
  obtain ⟨-, -, a, b⟩ := taylor x hx
  have a' := mul_le_mul_of_nonneg_left a hx
  have b' := mul_le_mul_of_nonneg_left b hx
  constructor <;> nlinarith

/-- The mean values of the even powers of the sine. -/
lemma powers : (∫ s in (0 : ℝ)..2 * π, sin s ^ 2) = π ∧
    (∫ s in (0 : ℝ)..2 * π, sin s ^ 4) = 3 / 4 * π ∧
    (∫ s in (0 : ℝ)..2 * π, sin s ^ 6) = 5 / 8 * π ∧
    (∫ s in (0 : ℝ)..2 * π, sin s ^ 8) = 35 / 64 * π ∧
    (∫ s in (0 : ℝ)..2 * π, sin s ^ 10) = 63 / 128 * π := by
  have h2 : (∫ s in (0 : ℝ)..2 * π, sin s ^ 2) = π := by
    rw [integral_sin_pow (n := 0)]; simp
  have h4 : (∫ s in (0 : ℝ)..2 * π, sin s ^ 4) = 3 / 4 * π := by
    rw [integral_sin_pow (n := 2), h2]; simp; ring
  have h6 : (∫ s in (0 : ℝ)..2 * π, sin s ^ 6) = 5 / 8 * π := by
    rw [integral_sin_pow (n := 4), h4]; simp; ring
  have h8 : (∫ s in (0 : ℝ)..2 * π, sin s ^ 8) = 35 / 64 * π := by
    rw [integral_sin_pow (n := 6), h6]; simp; ring
  exact ⟨h2, h4, h6, h8, by rw [integral_sin_pow (n := 8), h8]; simp; ring⟩

lemma ii {f : ℝ → ℝ} (h : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2 * π) := h.intervalIntegrable _ _

lemma poly (a b c d e f : ℝ) : (∫ s in (0 : ℝ)..2 * π, (a + b * sin s ^ 2 + c * sin s ^ 4 +
    d * sin s ^ 6 + e * sin s ^ 8 + f * sin s ^ 10)) =
    (2 * a + b + 3 / 4 * c + 5 / 8 * d + 35 / 64 * e + 63 / 128 * f) * π := by
  obtain ⟨h2, h4, h6, h8, h10⟩ := powers
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, h2, h4, h6,
    h8, h10, smul_eq_mul]
  ring

lemma first_value : 4.805 < ∫ s in (0 : ℝ)..2 * π, cos (sin s) ∧
    (∫ s in (0 : ℝ)..2 * π, cos (sin s)) < 4.815 := by
  have a := intervalIntegral.integral_mono_on two_pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
    fun s _ => (show 1 + -(1 / 2) * sin s ^ 2 + 1 / 24 * sin s ^ 4 + -(1 / 720) * sin s ^ 6 +
      0 * sin s ^ 8 + 0 * sin s ^ 10 ≤ cos (sin s) by linarith [(cos_bounds (sin s)).2])
  have b := intervalIntegral.integral_mono_on two_pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
    fun s _ => (show cos (sin s) ≤ 1 + -(1 / 2) * sin s ^ 2 + 1 / 24 * sin s ^ 4 +
      0 * sin s ^ 6 + 0 * sin s ^ 8 + 0 * sin s ^ 10 by linarith [(cos_bounds (sin s)).1])
  rw [poly] at a b
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

lemma third_value : 2.755 < ∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s) ∧
    (∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s)) < 2.765 := by
  have a := intervalIntegral.integral_mono_on two_pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
    fun s _ => (show 0 + 1 * sin s ^ 2 + -(1 / 6) * sin s ^ 4 + 1 / 120 * sin s ^ 6 +
      -(1 / 5040) * sin s ^ 8 + 0 * sin s ^ 10 ≤ sin s * sin (sin s) by
        linarith [(sin_bounds (sin s)).1])
  have b := intervalIntegral.integral_mono_on two_pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
    fun s _ => (show sin s * sin (sin s) ≤ 0 + 1 * sin s ^ 2 + -(1 / 6) * sin s ^ 4 +
      1 / 120 * sin s ^ 6 + -(1 / 5040) * sin s ^ 8 + 1 / 362880 * sin s ^ 10 by
        linarith [(sin_bounds (sin s)).2])
  rw [poly] at a b
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

/-! ### The roads -/

lemma Driver.dir (h : Driver c γ θ) (s : ℝ) : U (θ s) = U (sin s + c * s) := by
  rw [sway_angle h.1 s, U_add, h.2.2, one_mul]

/-- The shift is the integral of the direction. -/
lemma Driver.shift (h : Driver c γ θ) :
    (γ (2 * π)).re = (∫ s in (0 : ℝ)..2 * π, cos (sin s + c * s)) ∧
    (γ (2 * π)).im = ∫ s in (0 : ℝ)..2 * π, sin (sin s + c * s) := by
  have d (s : ℝ) : HasDerivAt γ (U (sin s + c * s)) s := h.dir s ▸ h.1.v s
  have r (s : ℝ) : HasDerivAt (fun s => (γ s).re) (cos (sin s + c * s)) s := by
    rw [← U_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (d s)
  have i (s : ℝ) : HasDerivAt (fun s => (γ s).im) (sin (sin s + c * s)) s := by
    rw [← U_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (d s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => r s) (ii (by fun_prop)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => i s) (ii (by fun_prop)), h.2.1]
  simp

/-- An integrand that changes its sign if `s` is replaced by `2π - s` has the integral `0`. -/
lemma odd_zero {f : ℝ → ℝ} (h : ∀ s, f (2 * π - s) = -f s) :
    (∫ s in (0 : ℝ)..2 * π, f s) = 0 := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) f (2 * π)
  simp only [h, sub_self, sub_zero, intervalIntegral.integral_neg] at this
  linarith

lemma abs_of_im {z : ℂ} (h : z.im = 0) : ‖z‖ = |z.re| := by
  exact (Complex.abs_re_eq_norm.2 h).symm

/-- A road that is shifted by `v ≠ 0` after each period runs away for ever. -/
lemma runs_away (h : Continuous γ) {L : ℝ} (hL : 0 < L) {v : ℂ} (hv : v ≠ 0)
    (hM : ∀ s, γ (s + L) = γ s + v) : Tendsto (fun s => ‖γ s‖) atTop atTop := by
  have hper : Function.Periodic (fun s => γ s - ((s / L : ℝ) : ℂ) * v) L := fun s => by
    simp only [hM]
    rw [show (s + L) / L = s / L + 1 by field_simp]
    push_cast; ring
  have hc : Continuous fun s => γ s - ((s / L : ℝ) : ℂ) * v :=
    h.sub ((Complex.continuous_ofReal.comp (continuous_id.div_const L)).mul continuous_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) hc.continuousOn
  have hlin : Tendsto (fun s => s * (‖v‖ / L) - C) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_id.atTop_mul_const (div_pos (norm_pos_iff.2 hv) hL))
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with s hs
  obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ hL s
  have h1 := hC u (Ico_subset_Icc_self hu)
  have e' := congrArg norm e
  rw [← e'] at h1
  have h2 := norm_sub_norm_le (((s / L : ℝ) : ℂ) * v) (γ s)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, norm_of_nonneg (by positivity)] at h2
  have : s * (‖v‖ / L) = s / L * ‖v‖ := by ring
  linarith

lemma sin_mul_pos {y : ℝ} (h0 : y ≠ 0) (h1 : |y| ≤ 1) : 0 < y * sin y := by
  have hpi := pi_gt_three
  obtain ⟨a, b⟩ := abs_le.1 h1
  rcases h0.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (sin_neg_of_neg_of_neg_pi_lt h (by linarith))
  · exact mul_pos h (sin_pos_of_pos_of_lt_pi h (by linarith))

lemma three_points {s : ℝ} (hs : s ∈ Icc 0 (2 * π)) (h0 : s ≠ 0) (h1 : s ≠ π)
    (h2 : s ≠ 2 * π) : 0 < sin s * sin (sin s) := by
  refine sin_mul_pos (fun e => ?_) (abs_sin_le_one s)
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 e
  have hpi := pi_pos
  have a : 0 ≤ n := by
    by_contra! hl
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hs.1]
  have b : n ≤ 2 := by
    by_contra! hl
    have : (3 : ℝ) ≤ n := by exact_mod_cast hl
    nlinarith [hs.2]
  interval_cases n
  · exact h0 (by simpa using hn.symm)
  · exact h1 (by simpa using hn.symm)
  · exact h2 (by simpa using hn.symm)

/-- The third shift: one integral is `0`, the other is positive. -/
lemma third_shift : (∫ s in (0 : ℝ)..2 * π, cos (s + sin s)) =
      (∫ s in (0 : ℝ)..2 * π, cos s * cos (sin s)) - ∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s) ∧
    (∫ s in (0 : ℝ)..2 * π, cos s * cos (sin s)) = 0 ∧
    0 < ∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s) := by
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
    simp only [cos_add]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => sin (sin s))
      (fun s _ => by rw [mul_comm]; exact (hasDerivAt_sin s).sin) (ii (by fun_prop))]
    simp
  · refine intervalIntegral.integral_pos two_pi_pos (by fun_prop) (fun s _ => ?_)
      ⟨π / 2, ⟨by linarith, by linarith⟩,
        three_points ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)⟩
    by_cases h : sin s = 0
    · simp [h]
    · exact (sin_mul_pos h (abs_sin_le_one s)).le

/-- geo.roads.eg-three-drivers. The three roads from `0` in the direction `(1,0)` with the
curvatures `cos s`, `cos s + 1/3` and `cos s + 1`. -/
theorem three_drivers :
    -- the roads exist, the curvatures have the period `2π`, and `α` is `0`, `2π/3`, `2π`
    (∀ c, (∃ γ θ, Driver c γ θ) ∧ Function.Periodic (fun s => cos s + c) (2 * π)) ∧
    ((∫ s in (0 : ℝ)..2 * π, (cos s + 0)) = 0 ∧
      (∫ s in (0 : ℝ)..2 * π, (cos s + 1 / 3)) = 2 * π / 3 ∧
      (∫ s in (0 : ℝ)..2 * π, (cos s + 1)) = 2 * π) ∧
    -- the second road
    (∀ γ θ, Driver (1 / 3) γ θ → Function.Periodic γ (6 * π)) ∧
    -- the first road
    (∀ γ θ, Driver 0 γ θ → (∀ s, U (θ s) = U (sin s)) ∧
      ∃ v : ℂ, (∀ s, γ (s + 2 * π) = γ s + v) ∧
        v.re = (∫ s in (0 : ℝ)..2 * π, cos (sin s)) ∧
        v.im = (∫ s in (0 : ℝ)..2 * π, sin (sin s)) ∧
        0 < v.re ∧ v.im = 0 ∧ |‖v‖ - 4.81| < 0.005 ∧
        Tendsto (fun s => ‖γ s‖) atTop atTop) ∧
    -- the third road
    (∀ γ θ, Driver 1 γ θ → (∀ s, U (θ s) = U (s + sin s)) ∧ (∀ s, 0 ≤ cos s + 1) ∧
      (∀ s, θ (s + 2 * π) = θ s + 2 * π) ∧
      ∃ v : ℂ, (∀ s, γ (s + 2 * π) = γ s + v) ∧
        v.re = (∫ s in (0 : ℝ)..2 * π, cos (s + sin s)) ∧
        v.re = (∫ s in (0 : ℝ)..2 * π, cos s * cos (sin s)) -
          (∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s)) ∧
        (∫ s in (0 : ℝ)..2 * π, cos s * cos (sin s)) = 0 ∧
        (∀ s ∈ Icc 0 (2 * π), s ≠ 0 → s ≠ π → s ≠ 2 * π → 0 < sin s * sin (sin s)) ∧
        v ≠ 0 ∧ |‖v‖ - 2.76| < 0.005 ∧ Tendsto (fun s => ‖γ s‖) atTop atTop) := by
  have hpi := pi_pos
  refine ⟨fun c => ⟨?_, sway_periodic c⟩, ⟨?_, ?_, ?_⟩, fun γ θ h => ?_, fun γ θ h => ?_,
    fun γ θ h => ?_⟩
  · obtain ⟨γ, θ, h, h0, h1⟩ := exists_road (κ := fun s => cos s + c) (by fun_prop) 0 0
    exact ⟨γ, θ, h, h0, by rw [h1, U_zero]⟩
  · rw [← sway_turn]; ring
  · rw [← sway_turn]; ring
  · rw [← sway_turn]; ring
  · obtain ⟨_, _, hb, _⟩ := Periodic.periodic two_pi_pos h.1 (by fun_prop) (sway_periodic _)
      (sway_turn _)
    have hq : 2 * π * (1 / 3) / (2 * π) = 1 / 3 := by field_simp
    have := (hb ?_).2.2.1 1 3 (by norm_num) (by rw [hq]; norm_num)
    · convert this using 1; push_cast; ring
    · rintro ⟨k, hk⟩
      have e : (1 : ℝ) / 3 = k := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      have e' : (3 : ℝ) * k = 1 := by linarith
      have : 3 * k = 1 := by exact_mod_cast e'
      omega
  · obtain ⟨M, ⟨_, hM⟩, _, hc⟩ := Periodic.periodic two_pi_pos h.1 (by fun_prop)
      (sway_periodic _) (sway_turn _)
    have hs := (hc ⟨0, by simp⟩).1
    rw [h.2.1, sub_zero] at hs
    have hM' : ∀ s, γ (s + 2 * π) = γ s + γ (2 * π) := fun s => (hM s).trans (hs _)
    obtain ⟨hr, hi⟩ := h.shift
    simp only [zero_mul, add_zero] at hr hi
    have pos : 0 < (γ (2 * π)).re := by
      rw [hr]
      exact intervalIntegral.intervalIntegral_pos_of_pos (ii (by fun_prop))
        (fun s => cos_pos_of_le_one (abs_sin_le_one s)) two_pi_pos
    have im0 : (γ (2 * π)).im = 0 := by
      rw [hi]; exact odd_zero fun s => by rw [sin_two_pi_sub, sin_neg]
    refine ⟨fun s => by rw [h.dir]; simp, γ (2 * π), hM', hr, hi, pos, im0, ?_,
      runs_away h.1.cont two_pi_pos (fun e => by simp [e] at pos) hM'⟩
    rw [abs_of_im im0, abs_of_pos pos, hr, abs_lt]
    obtain ⟨a, b⟩ := first_value
    constructor <;> linarith
  · obtain ⟨M, ⟨_, hM⟩, _, hc⟩ := Periodic.periodic two_pi_pos h.1 (by fun_prop)
      (sway_periodic _) (sway_turn _)
    have hs := (hc ⟨1, by simp⟩).1
    rw [h.2.1, sub_zero] at hs
    have hM' : ∀ s, γ (s + 2 * π) = γ s + γ (2 * π) := fun s => (hM s).trans (hs _)
    obtain ⟨hr, hi⟩ := h.shift
    simp only [one_mul, add_comm (sin _)] at hr hi
    obtain ⟨t1, t2, t3⟩ := third_shift
    have im0 : (γ (2 * π)).im = 0 := by
      rw [hi]
      refine odd_zero fun s => ?_
      rw [sin_two_pi_sub, show 2 * π - s + -sin s = 2 * π - (s + sin s) by ring, sin_two_pi_sub]
    have hre : (γ (2 * π)).re = -∫ s in (0 : ℝ)..2 * π, sin s * sin (sin s) := by
      rw [hr, t1, t2, zero_sub]
    have ne : γ (2 * π) ≠ 0 := fun e => by rw [e, Complex.zero_re] at hre; linarith
    refine ⟨fun s => by rw [h.dir]; simp [add_comm], fun s => by linarith [neg_one_le_cos s],
      fun s => ?_, γ (2 * π), hM', hr, by rw [hr, t1], t2,
      fun s hs a b c => three_points hs a b c, ne, ?_, runs_away h.1.cont two_pi_pos ne hM'⟩
    · rw [sway_angle h.1 (s + 2 * π), sway_angle h.1 s, sin_add_two_pi]; ring
    · rw [abs_of_im im0, hre, abs_neg, abs_of_pos t3, abs_lt]
      obtain ⟨a, b⟩ := third_value
      constructor <;> linarith

end Arche.Lessons.Next.N10Roads.ThreeDrivers
