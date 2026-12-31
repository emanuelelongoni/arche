import Arche.Lessons.Astra.GeoEight1.Level

set_option autoImplicit false
open Complex Filter Set ModularForm EisensteinSeries ArithmeticFunction UpperHalfPlane
open scoped Real Topology ArithmeticFunction.sigma
noncomputable section

namespace Arche.Lessons.Astra.GeoEight1.Eisen
open Level Paths

def q (z : ℂ) := exp (2 * π * I * z)
def p (t : ℝ) := Real.exp (-(2 * π) * t)
def S (k : ℕ) (z : ℂ) := ∑' n : ℕ, (σ k n : ℂ) * z^n

lemma qp (t : ℝ) : q (ray t) = (p t : ℂ) := by
  simp only [q, p, ray, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_ofNat]
  congr 1
  linear_combination (2 * ↑π * t) * I_sq

private lemma pl (t : ℝ) (ht : 0 < t) : p t < 1 := by
  rw [p, Real.exp_lt_one_iff, neg_mul]
  exact neg_neg_of_pos (by positivity)

private lemma S_sum (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (σ k n : ℂ) * z^n) := by
  apply Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one (k+1) hz)
  intro n
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  gcongr
  exact mod_cast sigma_le_pow_succ k n

private lemma bound {r : ℝ} (hr : 0 < r) (n : ℕ) (z : ℂ) (hz : ‖z‖ < r) :
    ‖(σ 3 n : ℂ) * ((n : ℂ) * z^(n-1))‖ ≤ ‖(n : ℝ)^5 * r^n‖ * r⁻¹ := by
  simp only [norm_mul, Complex.norm_natCast, norm_pow, Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (Nat.cast_nonneg n)]
  by_cases hn : n = 0
  · simp [hn]
  have h : (σ 3 n : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast sigma_le_pow_succ 3 n
  calc
    _ ≤ (n : ℝ)^4 * (n * r^(n-1)) := by gcongr
    _ = _ := by
      conv_rhs => rw [show r^n = r^(n-1)*r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp

private lemma dsum {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => (σ 3 n : ℂ) * ((n : ℂ) * z^(n-1)) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  apply Summable.of_norm_bounded ((summable_norm_pow_mul_geometric_of_norm_lt_one 5
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hp.le])).mul_right r⁻¹)
  exact fun n => bound hp n z hr

lemma dS {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (S 3) (∑' n : ℕ, (σ 3 n : ℂ) * ((n : ℂ) * z^(n-1))) z := by
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  have hm : z ∈ Metric.ball (0 : ℂ) r := by simpa using hr
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun w : ℂ => (σ 3 n : ℂ) * w^n)
    (g' := fun n : ℕ => fun w : ℂ => (σ 3 n : ℂ) * ((n : ℂ) * w^(n-1)))
    ((summable_norm_pow_mul_geometric_of_norm_lt_one 5
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hp.le])).mul_right r⁻¹)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul _) (fun n w hw => bound hp n w (by simpa using hw))
    hm (S_sum 3 hz) hm

private lemma S_pnat (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ+, (σ k n : ℂ) * z^(n : ℕ)) = S k z := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n => (σ k n : ℂ) * z^n), S,
    (S_sum k hz).tsum_eq_zero_add]
  simp

lemma e4q (z : ℂ) (hz : 0 < z.im) : e4 z = 1 + 240 * S 3 (q z) := by
  let w : ℍ := ⟨z, hz⟩
  have he := q_expansion_bernoulli (k := 4) (by decide) (by decide) w
  simp_rw [zpow_natCast] at he
  rw [e4, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  change E (k := 4) (by decide) w = _
  rw [he, ← S_pnat 3 (show ‖q z‖ < 1 from norm_exp_two_pi_I_lt_one w)]
  norm_num [bernoulli_four, w, q]

private lemma e2q (z : ℂ) (hz : 0 < z.im) : e2 z = 1 - 24 * S 1 (q z) := by
  let w : ℍ := ⟨z, hz⟩
  rw [e2, UpperHalfPlane.ofComplex_apply_of_im_pos hz, E2_eq_tsum_cexp,
    ← S_pnat 1 (show ‖q z‖ < 1 from norm_exp_two_pi_I_lt_one w)]
  rfl

lemma Aq (z : ℂ) (hz : 0 < z.im) :
    A z = 720 * q z * deriv (S 3) (q z) := by
  let w : ℍ := ⟨z, hz⟩
  have hn : ‖q z‖ < 1 := norm_exp_two_pi_I_lt_one w
  have hd : HasDerivAt q (q z * (2 * π * I)) z := by
    simpa [q] using! ((hasDerivAt_id' z).const_mul (2 * π * I)).cexp
  have he : e4 =ᶠ[𝓝 z] fun x => 1 + 240 * S 3 (q x) := by
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact e4q y hy
  have ds := ((dS hn).differentiableAt.hasDerivAt.comp z hd).const_mul (240 : ℂ)
  have de := he.deriv_eq.trans (ds.const_add (1 : ℂ)).deriv
  have hD := congrFun Derivative.normalizedDerivOfComplex_E₄ w
  rw [A, e2, e4, e6, ofComplex_apply_of_im_pos hz]
  change (2 * ↑π * I)⁻¹ * deriv e4 z = (3 : ℂ)⁻¹ * (E2 w * E₄ w - E₆ w) at hD
  rw [de] at hD
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp at hD
  linear_combination -hD

private lemma inH (t : ℝ) (ht : 0 < t) : 0 < (ray t).im := by simpa [ray]
private lemma pnorm (t : ℝ) (ht : 0 < t) : ‖(p t : ℂ)‖ < 1 := by
  rw [norm_real, Real.norm_of_nonneg (show 0 < p t from Real.exp_pos _).le]
  exact pl t ht

private lemma S_real (k : ℕ) (u : ℝ) :
    S k u = ((∑' n : ℕ, (σ k n : ℝ) * u^n : ℝ) : ℂ) := by
  simp [S, Complex.ofReal_tsum]

private lemma A_series (t : ℝ) (ht : 0 < t) :
    A (ray t) = ((720 * p t * ∑' n : ℕ, (σ 3 n : ℝ) * (n * p t^(n-1)) : ℝ) : ℂ) := by
  rw [Aq _ (inH _ ht), qp, (dS (pnorm _ ht)).deriv]
  simp [Complex.ofReal_tsum]

theorem e2_real (t : ℝ) (ht : 0 < t) : ((e2 (ray t)).re : ℂ) = e2 (ray t) := by
  rw [e2q _ (inH _ ht), qp, S_real]
  simp

theorem e4_real (t : ℝ) (ht : 0 < t) : ((e4 (ray t)).re : ℂ) = e4 (ray t) := by
  rw [e4q _ (inH _ ht), qp, S_real]
  simp

theorem A_real (t : ℝ) (ht : 0 < t) : ((A (ray t)).re : ℂ) = A (ray t) := by
  rw [A_series _ ht, ofReal_re]

theorem e6_real (t : ℝ) (ht : 0 < t) : ((e6 (ray t)).re : ℂ) = e6 (ray t) := by
  have h : e6 (ray t) = e2 (ray t) * e4 (ray t) - A (ray t) := by unfold A; ring
  rw [h, ← e2_real t ht, ← e4_real t ht, ← A_real t ht]
  simp

theorem A_pos (t : ℝ) (ht : 0 < t) : 0 < (A (ray t)).re := by
  have hp : 0 < p t := Real.exp_pos _
  have hs : Summable fun n : ℕ => (σ 3 n : ℝ) * (n * p t^(n-1)) := by
    apply Complex.summable_ofReal.mp
    simpa using dsum (pnorm _ ht)
  rw [A_series _ ht, ofReal_re]
  apply mul_pos (by positivity)
  exact hs.tsum_pos (fun n => by positivity) 1 (by simp)

theorem e2_lt (t : ℝ) (ht : 0 < t) : (e2 (ray t)).re < 1 := by
  have hp : 0 < p t := Real.exp_pos _
  have hs : Summable fun n : ℕ => (σ 1 n : ℝ) * p t^n := by
    apply Complex.summable_ofReal.mp
    simpa using S_sum 1 (pnorm _ ht)
  have h := hs.tsum_pos (fun n => by positivity) 1 (by simpa using hp)
  rw [e2q _ (inH _ ht), qp, S_real]
  simp [h]

private lemma plim : Tendsto (fun t => (p t : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto p atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by simpa using neg_neg_of_pos (show 0 < 2 * π by positivity) : -(2*π) < 0))
  simpa using h.ofReal

lemma S_zero : S 3 0 = 0 := by
  unfold S
  have h : (fun n : ℕ => (σ 3 n : ℂ) * (0 : ℂ)^n) = fun _ => 0 := by
    funext n
    cases n <;> simp
  rw [h, tsum_zero]

theorem e4_lim : Tendsto (fun t => e4 (ray t)) atTop (𝓝 1) := by
  have hs := (dS (z := 0) (by simp)).continuousAt.tendsto.comp plim
  have h := (hs.const_mul 240).const_add 1
  rw [S_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, e4q _ (inH _ ht), qp]

theorem A_lim : Tendsto (fun t : ℝ => (t : ℂ) * A (ray t)) atTop (𝓝 0) := by
  have hs : DifferentiableOn ℂ (S 3) (Metric.ball 0 1) :=
    fun z hz => (dS (by simpa using hz)).differentiableAt.differentiableWithinAt
  have hc := (hs.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).deriv.continuousAt
  have hq : Tendsto (fun t : ℝ => t * p t) atTop (𝓝 0) := by
    simpa [p] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * π) (by positivity)
  have h := (hq.ofReal.const_mul 720).mul (hc.tendsto.comp plim)
  simp only [ofReal_zero, mul_zero, zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Aq _ (inH _ ht), qp, Function.comp_apply, ofReal_mul]
  ring

end Arche.Lessons.Astra.GeoEight1.Eisen
