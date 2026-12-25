import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Three maps in their own coordinates

Certificate for `x.top.fixed.guess-the-coordinate.solution`.
-/

namespace Arche.Lessons.Next.N14Fixed.GuessCoordinate

open Filter Topology Complex

/-! ## Step 1: `f(z) = 2z + z²` and the logarithm -/

/-- The map of part (a). -/
def f (z : ℂ) : ℂ := 2 * z + z ^ 2

/-- The coordinate of part (a), with the principal branch. -/
noncomputable def phiA (z : ℂ) : ℂ := log (1 + z)

/-- `1 + f(z) = (1 + z)²`. -/
theorem one_add_f (z : ℂ) : 1 + f z = (1 + z) ^ 2 := by unfold f; ring

theorem one_add_iterate (z : ℂ) (n : ℕ) : 1 + f^[n] z = (1 + z) ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', one_add_f, ih, ← pow_mul, ← pow_succ]

theorem phiA_analytic : AnalyticAt ℂ phiA 0 :=
  (analyticAt_const.add analyticAt_id).clog (by simp)

theorem phiA_deriv : HasDerivAt phiA 1 0 := by
  have h : HasDerivAt (fun z : ℂ => 1 + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add 1
  exact (h.clog (by simp)).congr_deriv (by simp)

/-- Near `0` we have `log ((1 + z)²) = 2 log (1 + z)`. -/
theorem phiA_eq : ∀ᶠ z in 𝓝 (0 : ℂ), phiA (f z) = 2 * phiA z := by
  have hc : ContinuousAt (fun z => (2 * phiA z).im) 0 :=
    continuous_im.continuousAt.comp (continuousAt_const.mul phiA_analytic.continuousAt)
  have h0 : (2 * phiA 0).im = 0 := by simp [phiA]
  have hI : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 ((2 * phiA 0).im) := by
    rw [h0]; exact Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + z ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
  filter_upwards [hc hI, h1] with z hz hne
  have e : (1 + z) ^ 2 = exp (2 * phiA z) := by
    rw [two_mul, exp_add, phiA, exp_log hne, sq]
  rw [phiA, one_add_f, e, log_exp hz.1 hz.2.le]

/-! ## Step 2: `g(z) = z / (2 - z)` -/

/-- The map of part (b). -/
noncomputable def g (z : ℂ) : ℂ := z / (2 - z)

/-- The coordinate of part (b). -/
noncomputable def phiB (z : ℂ) : ℂ := z / (1 - z)

theorem ne_of_norm {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 ∧ 2 - z ≠ 0 := by
  constructor <;> intro h <;> rw [← sub_eq_zero.1 h] at hz <;> norm_num at hz

/-- The unit disc is mapped into itself. -/
theorem g_disc {z : ℂ} (hz : ‖z‖ < 1) : ‖g z‖ < 1 := by
  have h := norm_sub_norm_le (2 : ℂ) z
  rw [Complex.norm_ofNat] at h
  rw [g, norm_div, div_lt_one (by linarith)]
  linarith

/-- `φ(g(z)) = φ(z) / 2`. -/
theorem phiB_eq {z : ℂ} (hz : ‖z‖ < 1) : phiB (g z) = 1 / 2 * phiB z := by
  obtain ⟨h1, h2⟩ := ne_of_norm hz
  have h3 : (2 : ℂ) - z - z ≠ 0 := by
    have : (2 : ℂ) - z - z = 2 * (1 - z) := by ring
    rw [this]; exact mul_ne_zero two_ne_zero h1
  have e : 1 - z / (2 - z) = 2 * (1 - z) / (2 - z) := by field_simp; ring
  rw [phiB, phiB, g, e]
  field_simp

theorem g_iterate_disc {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) : ‖g^[n] z‖ < 1 := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact g_disc ih

/-- `φ(g^n(z)) = 2⁻ⁿ φ(z)`. -/
theorem phiB_iterate {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) : phiB (g^[n] z) = (1 / 2) ^ n * phiB z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', phiB_eq (g_iterate_disc hz n), ih, pow_succ]; ring

/-- From `w = z / (1 - z)` we get `z = w / (1 + w)`. -/
theorem phiB_back {z : ℂ} (hz : ‖z‖ < 1) : z = phiB z / (1 + phiB z) := by
  have h1 := (ne_of_norm hz).1
  have : 1 + phiB z = 1 / (1 - z) := by unfold phiB; field_simp; ring
  rw [this, phiB]; field_simp

/-- The formula for `g^n`; the denominator is not zero in the unit disc. -/
theorem g_iterate {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    2 ^ n - (2 ^ n - 1) * z ≠ 0 ∧ g^[n] z = z / (2 ^ n - (2 ^ n - 1) * z) := by
  have h1 := (ne_of_norm hz).1
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hd : (2 : ℂ) ^ n - (2 ^ n - 1) * z ≠ 0 := by
    intro h
    -- otherwise `2^n (1 - z) + z = 0`: compare the real parts
    have e : (2 : ℂ) ^ n * (1 - z) + z = 0 := by linear_combination h
    have hr := congrArg Complex.re e
    have hc : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, add_re, re_ofReal_mul, sub_re, one_re, zero_re] at hr
    have hz1 : z.re < 1 := (re_le_norm z).trans_lt hz
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨hd, ?_⟩
  rw [phiB_back (g_iterate_disc hz n), phiB_iterate hz n, phiB, one_div, inv_pow]
  have e : 1 + ((2 : ℂ) ^ n)⁻¹ * (z / (1 - z)) =
      (2 ^ n - (2 ^ n - 1) * z) / (2 ^ n * (1 - z)) := by field_simp; ring
  rw [e]
  field_simp

theorem phiB_analytic : AnalyticAt ℂ phiB 0 :=
  AnalyticAt.fun_div analyticAt_id (AnalyticAt.fun_sub analyticAt_const analyticAt_id) (by simp)

theorem phiB_deriv : HasDerivAt phiB 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).fun_div ((hasDerivAt_id' (0 : ℂ)).const_sub 1) (by simp)
  exact this.congr_deriv (by simp)

theorem g_deriv : HasDerivAt g (1 / 2) 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).fun_div ((hasDerivAt_id' (0 : ℂ)).const_sub 2) (by simp)
  exact this.congr_deriv (by norm_num)

/-! ## Step 3: `k(z) = z² / (2 - z²)` -/

/-- The map of part (c). -/
noncomputable def k (z : ℂ) : ℂ := z ^ 2 / (2 - z ^ 2)

/-- The square root of `1 - z²` that is `1` at `z = 0`. -/
noncomputable def q (z : ℂ) : ℂ := (1 - z ^ 2) ^ (((2 : ℕ) : ℂ)⁻¹)

/-- The coordinate of part (c). -/
noncomputable def phiC (z : ℂ) : ℂ := z / (1 + q z)

/-- `u ↦ 2u / (1 + u²)`. -/
noncomputable def j (u : ℂ) : ℂ := 2 * u / (1 + u ^ 2)

theorem q_sq (z : ℂ) : q z ^ 2 = 1 - z ^ 2 := cpow_nat_inv_pow _ two_ne_zero

theorem q_zero : q 0 = 1 := by simp [q]

theorem q_analytic : AnalyticAt ℂ q 0 :=
  AnalyticAt.cpow (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_pow analyticAt_id 2))
    analyticAt_const (by simp)

theorem one_add_q : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + q z ≠ 0 := by
  have h : ContinuousAt (fun z => 1 + q z) 0 := continuousAt_const.add q_analytic.continuousAt
  exact h.eventually_ne (by rw [q_zero]; norm_num)

theorem phiC_zero : phiC 0 = 0 := by simp [phiC]

theorem phiC_analytic : AnalyticAt ℂ phiC 0 :=
  AnalyticAt.fun_div analyticAt_id (AnalyticAt.fun_add analyticAt_const q_analytic)
    (by rw [q_zero]; norm_num)

/-- `φ'(0) = 1/2`. -/
theorem phiC_deriv : HasDerivAt phiC (1 / 2) 0 := by
  have hq := q_analytic.differentiableAt.hasDerivAt
  have := (hasDerivAt_id' (0 : ℂ)).fun_div (hq.const_add 1) (by rw [q_zero]; norm_num)
  exact this.congr_deriv (by rw [q_zero]; norm_num)

/-- `u = φ(z)` satisfies `1 + u² = 2 / (1 + q)` and so `2u / (1 + u²) = z`. -/
theorem j_phiC {z : ℂ} (h : 1 + q z ≠ 0) : 1 + phiC z ^ 2 = 2 / (1 + q z) ∧ j (phiC z) = z := by
  have e : 1 + phiC z ^ 2 = 2 / (1 + q z) := by
    have hz : z ^ 2 = (1 - q z) * (1 + q z) := by linear_combination q_sq z
    rw [phiC, div_pow, hz]
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [j, e, phiC]
  field_simp

/-- `u ↦ 2u / (1 + u²)` has the derivative `2` at `0`. -/
theorem j_deriv : HasStrictDerivAt j 2 0 := by
  have ha : AnalyticAt ℂ j 0 := AnalyticAt.fun_div
    (AnalyticAt.fun_mul analyticAt_const analyticAt_id)
    (AnalyticAt.fun_add analyticAt_const (AnalyticAt.fun_pow analyticAt_id 2)) (by simp)
  have h1 : HasDerivAt (fun u : ℂ => 2 * u) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have h2 : HasDerivAt (fun u : ℂ => 1 + u ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).const_add 1
  have h3 : HasDerivAt j 2 0 := (h1.fun_div h2 (by simp)).congr_deriv (by simp)
  have := ha.hasStrictDerivAt
  rwa [h3.deriv] at this

/-- So it is injective near `0`: the equation has only one small solution. -/
theorem j_injective : ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn j U := by
  have h := j_deriv.eventually_left_inverse two_ne_zero
  exact ⟨_, h, fun x hx y hy e => by
    have hx' := hx
    have hy' := hy
    simp only [Set.mem_ofPred_eq] at hx' hy'
    rw [← hx', ← hy', e]⟩

/-- `k(z) = 2u² / (1 + u⁴)` for `z = 2u / (1 + u²)`. -/
theorem k_j {u : ℂ} (h : 1 + u ^ 2 ≠ 0) (h4 : 1 + u ^ 4 ≠ 0) : k (j u) = j (u ^ 2) := by
  have e : 2 - (2 * u / (1 + u ^ 2)) ^ 2 = 2 * (1 + u ^ 4) / (1 + u ^ 2) ^ 2 := by
    field_simp; ring
  have h4' : 1 + (u ^ 2) ^ 2 ≠ 0 := by rwa [← pow_mul]
  rw [k, j, e, j, ← pow_mul]
  norm_num
  field_simp

/-- Near `0` we have `φ(k(z)) = φ(z)²`. -/
theorem phiC_eq : ∀ᶠ z in 𝓝 (0 : ℂ), phiC (k z) = phiC z ^ 2 := by
  obtain ⟨U, hU, hinj⟩ := j_injective
  have hk : ContinuousAt k 0 :=
    (AnalyticAt.fun_div (AnalyticAt.fun_pow analyticAt_id 2)
      (AnalyticAt.fun_sub analyticAt_const (AnalyticAt.fun_pow analyticAt_id 2))
      (by simp) : AnalyticAt ℂ (fun z : ℂ => z ^ 2 / (2 - z ^ 2)) 0).continuousAt
  have hk0 : k 0 = 0 := by simp [k]
  have hkt : Tendsto k (𝓝 0) (𝓝 0) := by have := hk.tendsto; rwa [hk0] at this
  have hp : Tendsto phiC (𝓝 0) (𝓝 0) := by
    have := phiC_analytic.continuousAt.tendsto; rwa [phiC_zero] at this
  have hq : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + q z ≠ 0 :=
    one_add_q
  have hp2 : Tendsto (fun z => phiC z ^ 2) (𝓝 0) (𝓝 0) := by simpa using hp.pow 2
  have hp4 : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + phiC z ^ 4 ≠ 0 := by
    have : Tendsto (fun z => 1 + phiC z ^ 4) (𝓝 0) (𝓝 1) := by
      simpa using (hp.pow 4).const_add 1
    exact this.eventually_ne one_ne_zero
  filter_upwards [hq, hkt.eventually hq, hp4, hp2 hU, (hp.comp hkt) hU] with z h1 h2 h4 h5 h6
  refine hinj h6 h5 ?_
  obtain ⟨e1, e2⟩ := j_phiC h1
  have hne : 1 + phiC z ^ 2 ≠ 0 := by rw [e1]; exact div_ne_zero two_ne_zero h1
  change j (phiC (k z)) = _
  rw [(j_phiC h2).2, ← k_j hne h4, e2]

/-! ## Step 4: doubling the angle -/

/-- With `z = 1/t` the map `k` becomes `t ↦ 2t² - 1`. -/
theorem k_inv {t : ℂ} (ht : t ≠ 0) : 1 / k (1 / t) = 2 * t ^ 2 - 1 := by
  rw [k, one_div_div]
  field_simp

/-- `x.top.fixed.guess-the-coordinate.solution`.
(a) `φ(z) = log (1 + z)` and `f^n(z) = (1 + z)^(2^n) - 1`.
(b) `φ(z) = z / (1 - z)` with the factor `g'(0) = 1/2`, and `g^n(z) = z / (2^n - (2^n - 1) z)`, in the
unit disc.
(c) `φ(z) = z / (1 + √(1 - z²))` with the root that is `1` at `0`; in the coordinate `t = 1/z` the map
`k` is `t ↦ 2t² - 1`, which is `cos θ ↦ cos 2θ`; and `1/z = (u + 1/u)/2` for `u = φ(z)`, which is
Euler's formula for `u = e^{iθ}`, where doubling the angle squares `u`. -/
theorem guess_the_coordinate :
    (AnalyticAt ℂ phiA 0 ∧ phiA 0 = 0 ∧ HasDerivAt phiA 1 0 ∧
      (∀ᶠ z in 𝓝 0, phiA (f z) = 2 * phiA z) ∧ ∀ z n, f^[n] z = (1 + z) ^ 2 ^ n - 1) ∧
    (AnalyticAt ℂ phiB 0 ∧ phiB 0 = 0 ∧ HasDerivAt phiB 1 0 ∧ HasDerivAt g (1 / 2) 0 ∧
      (∀ z : ℂ, ‖z‖ < 1 → phiB (g z) = 1 / 2 * phiB z) ∧
      ∀ z : ℂ, ‖z‖ < 1 → ∀ n : ℕ,
        2 ^ n - (2 ^ n - 1) * z ≠ 0 ∧ g^[n] z = z / (2 ^ n - (2 ^ n - 1) * z)) ∧
    (AnalyticAt ℂ q 0 ∧ q 0 = 1 ∧ (∀ z, q z ^ 2 = 1 - z ^ 2) ∧
      AnalyticAt ℂ phiC 0 ∧ phiC 0 = 0 ∧ HasDerivAt phiC (1 / 2) 0 ∧
      ∀ᶠ z in 𝓝 0, phiC (k z) = phiC z ^ 2) ∧
    ((∀ t : ℂ, t ≠ 0 → 1 / k (1 / t) = 2 * t ^ 2 - 1) ∧
      (∀ θ : ℂ, cos θ ≠ 0 → 1 / k (1 / cos θ) = cos (2 * θ)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → 1 / z = 1 / 2 * (phiC z + 1 / phiC z)) ∧
      ∀ θ : ℂ, cos θ = 1 / 2 * (exp (I * θ) + 1 / exp (I * θ)) ∧
        exp (I * (2 * θ)) = exp (I * θ) ^ 2) := by
  refine ⟨⟨phiA_analytic, by simp [phiA], phiA_deriv, phiA_eq, fun z n => ?_⟩,
    ⟨phiB_analytic, by simp [phiB], phiB_deriv, g_deriv, fun z hz => phiB_eq hz,
      fun z hz n => g_iterate hz n⟩,
    ⟨q_analytic, q_zero, q_sq, phiC_analytic, phiC_zero, phiC_deriv, phiC_eq⟩,
    fun t ht => k_inv ht, fun θ hθ => ?_, ?_, fun θ => ⟨?_, ?_⟩⟩
  · rw [← one_add_iterate]; ring
  · rw [k_inv hθ, cos_two_mul]
  · have hq : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + q z ≠ 0 :=
      one_add_q
    filter_upwards [hq] with z h1 hz
    obtain ⟨e1, e2⟩ := j_phiC h1
    have hu : phiC z ≠ 0 := div_ne_zero hz h1
    conv_lhs => rw [← e2, j]
    field_simp
    ring
  · rw [one_div (exp _), ← exp_neg, Complex.cos, mul_comm I θ, neg_mul]; ring
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring

end Arche.Lessons.Next.N14Fixed.GuessCoordinate
