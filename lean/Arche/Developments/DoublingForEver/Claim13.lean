import Arche.Developments.DoublingForEver.Claim12
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace Arche.Developments.DoublingForEver.Claim13

open Filter Finset Topology
open scoped Nat
open Claim6 (partialSum)

/-!
Certificate for the claim `m13` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the footnote
on the method of Borel in the section "To the other side": the form with the weights `e^(-t) t^n / n!`
and the form with an integral agree for `1 + z + z² + ...`, but not for every series.

`partialSum a n` is `a_0 + ... + a_n`, and `shift a` is the series without its first term. The numbers
are real or complex.
-/

section

variable {K : Type*} [RCLike K]

/-- The form of the text: the average `e^(-t) ∑ s_n t^n / n!` of the partial sums `s_n`. The method
takes its limit for `t → ∞`. -/
noncomputable def weightForm (a : ℕ → K) (t : ℝ) : K :=
  (Real.exp (-t) : K) * ∑' n : ℕ, partialSum a n * (t : K) ^ n / (n ! : K)

/-- The form with an integral: the integral from `0` to `T` of `e^(-t) ∑ a_n t^n / n!`, with the terms
`a_n`. The method takes its limit for `T → ∞`. -/
noncomputable def integralForm (a : ℕ → K) (T : ℝ) : K :=
  ∫ t in (0 : ℝ)..T, (Real.exp (-t) : K) * ∑' n : ℕ, a n * (t : K) ^ n / (n ! : K)

end

/-! ### The geometric series -/

/-- The series of `e^w`. -/
lemma expSum (w : ℂ) : HasSum (fun n : ℕ => w ^ n / (n ! : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

/-- For the terms `z^n` the sum under the integral is `e^(zt)`. -/
lemma termSum (z : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => z ^ n * (t : ℂ) ^ n / (n ! : ℂ)) (Complex.exp (z * t)) := by
  simpa only [mul_pow] using expSum (z * t)

/-- The sum with the partial sums, for `z ≠ 1`. -/
lemma partSum {z : ℂ} (hz : z ≠ 1) (t : ℝ) :
    HasSum (fun n : ℕ => partialSum (fun k => z ^ k) n * (t : ℂ) ^ n / (n ! : ℂ))
      ((Complex.exp t - z * Complex.exp (z * t)) / (1 - z)) := by
  have h0 : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  convert ((expSum t).sub ((termSum z t).mul_left z)).div_const (1 - z) using 1
  funext n
  have g : partialSum (fun k => z ^ k) n = (1 - z ^ (n + 1)) / (1 - z) := by
    rw [partialSum, eq_div_iff h0, geom_sum_mul_neg]
  rw [g, pow_succ]
  ring

/-- The sum with the partial sums `n + 1`, for `z = 1`. -/
lemma partSum_one (t : ℝ) :
    HasSum (fun n : ℕ => partialSum (fun k => (1 : ℂ) ^ k) n * (t : ℂ) ^ n / (n ! : ℂ))
      ((1 + t) * Complex.exp t) := by
  have h1 : HasSum (fun n : ℕ => (n : ℂ) * (t : ℂ) ^ n / (n ! : ℂ)) (t * Complex.exp t) := by
    rw [← hasSum_nat_add_iff' 1]
    convert (expSum t).mul_left (t : ℂ) using 1
    · funext n
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · simp
  convert (expSum t).add h1 using 1
  · funext n
    simp only [partialSum, one_pow, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  · ring

/-- The weighted form in the complex numbers. -/
lemma weightForm_complex (a : ℕ → ℂ) (t : ℝ) : weightForm a t =
    ((Real.exp (-t) : ℝ) : ℂ) * ∑' n : ℕ, partialSum a n * (t : ℂ) ^ n / (n ! : ℂ) := rfl

lemma weight_value {z : ℂ} (hz : z ≠ 1) (t : ℝ) :
    weightForm (fun k => z ^ k) t = (1 - z * Complex.exp ((z - 1) * t)) / (1 - z) := by
  rw [weightForm_complex, (partSum hz t).tsum_eq]
  have e1 : ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp t = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  have e2 : ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp (z * t) = Complex.exp ((z - 1) * t) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← e2]
  linear_combination e1 / (1 - z)

lemma weight_one (t : ℝ) : weightForm (fun k => (1 : ℂ) ^ k) t = 1 + t := by
  rw [weightForm_complex, (partSum_one t).tsum_eq]
  have e1 : ((Real.exp (-t) : ℝ) : ℂ) * Complex.exp t = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  linear_combination (1 + (t : ℂ)) * e1

lemma under (z : ℂ) (t : ℝ) :
    ((Real.exp (-t) : ℝ) : ℂ) * ∑' n : ℕ, z ^ n * (t : ℂ) ^ n / (n ! : ℂ) =
      Complex.exp ((z - 1) * t) := by
  rw [(termSum z t).tsum_eq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma integral_value {z : ℂ} (hz : z ≠ 1) (T : ℝ) :
    integralForm (fun k => z ^ k) T = (1 - Complex.exp ((z - 1) * T)) / (1 - z) := by
  have h0 : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have h : integralForm (fun k => z ^ k) T = ∫ t in (0 : ℝ)..T, Complex.exp ((z - 1) * t) :=
    intervalIntegral.integral_congr fun t _ => under z t
  rw [h, integral_exp_mul_complex h0, ← neg_div_neg_eq]
  simp

lemma integral_one (T : ℝ) : integralForm (fun k => (1 : ℂ) ^ k) T = T := by
  have h : integralForm (fun k => (1 : ℂ) ^ k) T = ∫ t in (0 : ℝ)..T, (1 : ℂ) :=
    intervalIntegral.integral_congr fun t _ => (under 1 t).trans (by simp)
  rw [h]
  simp

/-- `e^(wt)` goes to `0` if the real part of `w` is negative. -/
lemma fades {w : ℂ} (hw : w.re < 0) : Tendsto (fun t : ℝ => Complex.exp (w * t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : Tendsto (fun t : ℝ => Real.exp (w.re * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hw)
  refine this.congr fun t => ?_
  rw [Complex.norm_exp]
  simp

/-- If the real part of `w ≠ 0` is not negative, `e^(wt)` has no limit: it stays at least as large as
`1`, and from `t` to `t + h` it is multiplied by `e^(wh)`. -/
lemma no_limit {w : ℂ} (hw : 0 ≤ w.re) (h0 : w ≠ 0) (l : ℂ) :
    ¬ Tendsto (fun t : ℝ => Complex.exp (w * t)) atTop (𝓝 l) := by
  intro h
  have l1 : 1 ≤ ‖l‖ := by
    refine ge_of_tendsto h.norm ((eventually_ge_atTop 0).mono fun t ht => ?_)
    rw [Complex.norm_exp]
    refine Real.one_le_exp ?_
    simpa using mul_nonneg hw ht
  have l0 : l ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le l1)
  have one : ∀ s : ℝ, Complex.exp (w * s) = 1 := fun s => by
    have a := h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
    have b := h.mul_const (Complex.exp (w * s))
    have e := tendsto_nhds_unique (a.congr fun t => by
      simp only [Function.comp_apply, id]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring) b
    exact (mul_left_cancel₀ l0 (by rw [mul_one]; exact e)).symm
  have d : HasDerivAt (fun s : ℝ => Complex.exp (w * s)) (Complex.exp (w * (0 : ℝ)) * (w * 1)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul w).cexp
  have c : HasDerivAt (fun s : ℝ => Complex.exp (w * s)) 0 0 := by
    simp only [one]
    exact hasDerivAt_const _ _
  have := d.unique c
  simp at this
  exact h0 this

/-- `1 + t` and `t` have no limit. -/
lemma grows (c l : ℂ) : ¬ Tendsto (fun t : ℝ => c + (t : ℂ)) atTop (𝓝 l) := by
  intro h
  have r := (Complex.continuous_re.tendsto _).comp h
  refine not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_left atTop c.re tendsto_id) l.re (r.congr fun t => ?_)
  simp

/-! ### The other series -/

open Claim12 (terms sinSums)

/-- The sum under the integral, for the series of `m12` without its first term. -/
lemma inner (t : ℝ) : HasSum (fun n : ℕ => shift (terms sinSums) n * t ^ n / n !)
    (Real.cos (Real.exp t) * Real.exp t - Real.sin (Real.exp t)) := by
  convert (Claim12.cos_sum t).sub (Claim12.sin_sum t) using 2 with n
  rw [shift, terms]
  ring

/-- The sum with the partial sums, for the same series. -/
lemma outer (t : ℝ) : HasSum (fun n : ℕ => partialSum (shift (terms sinSums)) n * t ^ n / n !)
    (Real.cos (Real.exp t) * Real.exp t - sinSums 0 * Real.exp t) := by
  have e : HasSum (fun n : ℕ => t ^ n / n !) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  convert (Claim12.cos_sum t).sub (e.mul_left (sinSums 0)) using 2 with n
  rw [Claim12.partialSum_shift_terms]
  ring

/-- The integral is `e^(-T) sin (e^T) - sin 1`. -/
lemma integral_sin (T : ℝ) : integralForm (shift (terms sinSums)) T =
    Real.exp (-T) * Real.sin (Real.exp T) - Real.sin 1 := by
  have h : integralForm (shift (terms sinSums)) T =
      ∫ t in (0 : ℝ)..T, (Real.cos (Real.exp t) - Real.exp (-t) * Real.sin (Real.exp t)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [(inner t).tsum_eq, Real.exp_neg]
    field_simp
  have d : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t) * Real.sin (Real.exp t))
      (Real.cos (Real.exp t) - Real.exp (-t) * Real.sin (Real.exp t)) t := fun t => by
    convert ((hasDerivAt_neg t).exp).mul ((Real.hasDerivAt_exp t).sin) using 1
    rw [Real.exp_neg]
    field_simp
    ring
  rw [h, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The claim `m13`. -/
theorem certificate :
    -- the two forms for `1 + z + z² + ...` with a complex `z`: all sums converge,
    (∀ (z : ℂ) (t : ℝ),
      Summable (fun n : ℕ => partialSum (fun k => z ^ k) n * (t : ℂ) ^ n / (n ! : ℂ)) ∧
      Summable (fun n : ℕ => z ^ n * (t : ℂ) ^ n / (n ! : ℂ))) ∧
    -- the forms can be calculated,
    (∀ (z : ℂ), z ≠ 1 → ∀ t : ℝ,
      weightForm (fun k => z ^ k) t = (1 - z * Complex.exp ((z - 1) * t)) / (1 - z) ∧
      integralForm (fun k => z ^ k) t = (1 - Complex.exp ((z - 1) * t)) / (1 - z)) ∧
    -- both go to `1/(1 - z)` if the real part of `z` is less than `1`,
    (∀ z : ℂ, z.re < 1 →
      Tendsto (weightForm fun k => z ^ k) atTop (𝓝 (1 / (1 - z))) ∧
      Tendsto (integralForm fun k => z ^ k) atTop (𝓝 (1 / (1 - z)))) ∧
    -- and each has a limit only then
    (∀ z : ℂ, ((∃ l, Tendsto (weightForm fun k => z ^ k) atTop (𝓝 l)) ↔ z.re < 1) ∧
      ((∃ l, Tendsto (integralForm fun k => z ^ k) atTop (𝓝 l)) ↔ z.re < 1)) ∧
    -- a series for which the forms do not agree: let the partial sums of `a` give `sin (e^t)`, and take
    -- `a` without its first term; all sums converge, the integral gives a number, the weights give none
    ∃ a : ℕ → ℝ,
      (∀ t : ℝ, HasSum (fun n : ℕ => partialSum a n * t ^ n / n !) (Real.sin (Real.exp t))) ∧
      (∀ t : ℝ, Summable (fun n : ℕ => partialSum (shift a) n * t ^ n / n !) ∧
        Summable (fun n : ℕ => shift a n * t ^ n / n !)) ∧
      Tendsto (integralForm (shift a)) atTop (𝓝 (-Real.sin 1)) ∧
      ¬ ∃ l, Tendsto (weightForm (shift a)) atTop (𝓝 l) := by
  have low : ∀ z : ℂ, z.re < 1 →
      Tendsto (weightForm fun k => z ^ k) atTop (𝓝 (1 / (1 - z))) ∧
      Tendsto (integralForm fun k => z ^ k) atTop (𝓝 (1 / (1 - z))) := fun z hz => by
    have h1 : z ≠ 1 := by rintro rfl; simp at hz
    have f := fades (w := z - 1) (by simpa using hz)
    constructor
    · have := ((f.const_mul z).const_sub 1).div_const (1 - z)
      rw [mul_zero, sub_zero] at this
      exact this.congr fun t => (weight_value h1 t).symm
    · have := (f.const_sub 1).div_const (1 - z)
      rw [sub_zero] at this
      exact this.congr fun t => (integral_value h1 t).symm
  refine ⟨fun z t => ⟨?_, (termSum z t).summable⟩, fun z hz t => ⟨weight_value hz t,
    integral_value hz t⟩, low, fun z => ⟨⟨?_, fun h => ⟨_, (low z h).1⟩⟩,
    ⟨?_, fun h => ⟨_, (low z h).2⟩⟩⟩, terms sinSums, fun t => ?_, fun t => ⟨?_, (inner t).summable⟩,
    ?_, ?_⟩
  · rcases eq_or_ne z 1 with rfl | hz
    · exact (partSum_one t).summable
    · exact (partSum hz t).summable
  · rintro ⟨l, h⟩
    by_contra k
    rw [not_lt] at k
    rcases eq_or_ne z 1 with rfl | hz
    · exact grows 1 l (h.congr weight_one)
    · have z0 : z ≠ 0 := by rintro rfl; norm_num at k
      have h0 : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
      refine no_limit (w := z - 1) (by simpa using k) (sub_ne_zero.2 hz) _
        (((h.mul_const (1 - z)).const_sub 1).div_const z |>.congr fun t => ?_)
      rw [weight_value hz]
      field_simp
      ring
  · rintro ⟨l, h⟩
    by_contra k
    rw [not_lt] at k
    rcases eq_or_ne z 1 with rfl | hz
    · exact grows 0 l (h.congr fun t => by rw [integral_one, zero_add])
    · have h0 : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
      refine no_limit (w := z - 1) (by simpa using k) (sub_ne_zero.2 hz) _
        ((h.mul_const (1 - z)).const_sub 1 |>.congr fun t => ?_)
      rw [integral_value hz]
      field_simp
      ring
  · convert Claim12.sin_sum t using 2 with n
    rw [Claim12.partialSum_terms]
    ring
  · exact (outer t).summable
  · have s : Tendsto (fun T => Real.exp (-T) * Real.sin (Real.exp T)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) Real.tendsto_exp_neg_atTop_nhds_zero
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    have := s.sub_const (Real.sin 1)
    rw [zero_sub] at this
    exact this.congr fun t => (integral_sin t).symm
  · rintro ⟨l, h⟩
    refine Claim12.cos_exp_no_limit (l + sinSums 0)
      ((h.add_const (sinSums 0)).congr fun t => ?_)
    rw [weightForm]
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [(outer t).tsum_eq, Real.exp_neg]
    field_simp
    ring

end Arche.Developments.DoublingForEver.Claim13
