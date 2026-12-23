import Mathlib
import Arche.Lessons.Tauberian.Cesaro
import Arche.Lessons.Tauberian.Littlewood

open Filter Finset Topology Complex MeasureTheory
namespace Arche.Lessons.Tauberian.Oscillating
noncomputable section

def r : ℂ := -1-I
def f (x : ℝ) := (x : ℂ)^r
def a (n : ℕ) := if n = 0 then 0 else f n
def p (n : ℕ) := (n : ℂ)^(-I)
def err (n : ℕ) := a n - I * (p (n+1) - p n)

lemma size {x : ℝ} (h : 0 < x) : ‖f x‖ = x⁻¹ := by
  rw [f,norm_cpow_eq_rpow_re_of_pos h]
  simp [r,Real.rpow_neg h.le]

lemma comparison : Summable err := by
  apply (summable_nat_add_iff 1).mp
  have sm := (summable_nat_add_iff 1).mpr
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left ‖r‖)
  apply Summable.of_norm_bounded sm
  intro k
  let n := k+1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have ho : r ≠ 0 := by intro h; have := congrArg re h; norm_num [r] at this
  have hd (x : ℝ) (hx : x ∈ Set.Icc (n : ℝ) (n+1)) :
      HasDerivAt f (r * (x : ℂ)^(r-1)) x :=
    hasDerivAt_ofReal_cpow_const (hn.trans_le hx.1).ne' ho
  have hI : IntervalIntegrable f volume (n : ℝ) (n+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n+1)]
    exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have he : (∫ x in (n : ℝ)..(n+1), f x) = I * (p (n+1) - p n) := by
    have hr : r ≠ -1 := by simp [r]
    have hn' : (0 : ℝ) ∉ Set.uIcc (n : ℝ) (n+1) := by
      rw [Set.uIcc_of_le (by linarith : (n : ℝ) ≤ n+1)]
      exact fun h => hn.not_ge h.1
    unfold f p
    rw [integral_cpow (Or.inr ⟨hr,hn'⟩), show r+1 = -I by unfold r; ring]
    push_cast
    rw [div_eq_mul_inv,inv_neg,inv_I,neg_neg,mul_comm]
  have est (x : ℝ) (hx : x ∈ Set.Ico (n : ℝ) (n+1)) :
      ‖r * (x : ℂ)^(r-1)‖ ≤ ‖r‖ * ((n : ℝ)^2)⁻¹ := by
    have hx' := hn.trans_le hx.1
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx',show (r-1).re = -(2 : ℝ) by norm_num [r],
      Real.rpow_neg hx'.le,Real.rpow_two]
    have := hx.1
    gcongr
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hd x hx).hasDerivWithinAt) est
  change ‖err n‖ ≤ ‖r‖ * ((n : ℝ)^2)⁻¹
  rw [err, ← he, a, ite_eq_right (Nat.succ_ne_zero k), norm_sub_rev]
  have bound : ‖∫ x in (n : ℝ)..(n+1), f x - f n‖ ≤
      ‖r‖ * ((n : ℝ)^2)⁻¹ * |(n+1 : ℝ)-n| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) ≤ n+1)] at hx
    exact (h x ⟨hx.1.le,hx.2⟩).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [hx.2]))
  rw [intervalIntegral.integral_sub hI intervalIntegrable_const, intervalIntegral.integral_const] at bound
  simpa using bound

lemma oscillates (L : ℂ) (h : Tendsto p atTop (𝓝 L)) : False := by
  let X (k : ℕ) := Real.exp (k * Real.pi)
  have ht : Tendsto X atTop atTop := Real.tendsto_exp_atTop.comp
    ((tendsto_mul_const_atTop_of_pos Real.pi_pos).mpr tendsto_natCast_atTop_atTop)
  have hp := h.comp (tendsto_nat_floor_atTop.comp ht)
  have logerr := ((tendsto_nat_floor_div_atTop.comp ht).log one_ne_zero)
  rw [Real.log_one] at logerr
  have he := ((Complex.continuous_ofReal.continuousAt.tendsto.comp logerr).mul_const I).cexp
  have alt : Tendsto (fun k : ℕ => (-1 : ℂ)^k) atTop (𝓝 L) := by
    have H := hp.mul he
    rw [ofReal_zero,zero_mul,exp_zero,mul_one] at H
    apply H.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with k hk
    have hpos : 0 < (⌊X k⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hk.le
    change p ⌊X k⌋₊ * exp (↑(Real.log ((⌊X k⌋₊ : ℝ) / X k)) * I) = _
    rw [p, ← ofReal_natCast,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'),
      ← ofReal_log hpos.le,Real.log_div hpos.ne' (Real.exp_pos _).ne',ofReal_sub,
      ← exp_add]
    unfold X
    rw [Real.log_exp,ofReal_mul,ofReal_natCast]
    rw [show ∀ u : ℂ, u * -I + (u - k * ↑Real.pi) * I =
        k * -(↑Real.pi * I) by intro; ring,exp_natCast_mul,exp_neg,exp_pi_mul_I]
    simp
  have eq : L = L * (-1) := tendsto_nhds_unique
    (alt.comp (tendsto_add_atTop_nat 1)) (by simpa [Function.comp_def,pow_succ] using alt.mul_const (-1))
  have hl : L = 0 := by linear_combination eq / 2
  have one : ‖L‖ = 1 := tendsto_nhds_unique alt.norm (by simp)
  simp [hl] at one

lemma asymptotic : Tendsto (fun n => Cesaro.partialS a n - I*p n)
    atTop (𝓝 ((∑' n, err n) - I*p 0)) := by
  have ha : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [a,ite_eq_right hn.ne',size (by positivity)]
    rfl
  have h := (comparison.hasSum.tendsto_sum_nat.sub_const (I*p 0)).add ha
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold err Cesaro.partialS
  rw [sum_sub_distrib,← mul_sum,sum_range_sub,sum_range_succ]
  ring

/-- x.ana.tauberian.oscillating.solution. Integral comparison gives a
bounded oscillation, then Littlewood and Frobenius exclude both sums. -/
theorem oscillating :
    (∃ C, ∀ n, ‖Cesaro.partialS a n‖ ≤ C) ∧
    (∀ s, ¬ Tendsto (Cesaro.partialS a) atTop (𝓝 s)) ∧
    (∀ s, ¬ ((∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x : ℂ)^n)) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ)^n) (𝓝[<] 1) (𝓝 s))) ∧
    ∀ s, ¬ Tendsto (Cesaro.mean a) atTop (𝓝 s) := by
  have bdd : ∃ C, ∀ n, ‖Cesaro.partialS a n‖ ≤ C := by
    obtain ⟨C,hC⟩ := asymptotic.norm.bddAbove_range
    refine ⟨C+1, fun n => ?_⟩
    have hu : ‖I*p n‖ ≤ 1 := by
      by_cases h : n = 0
      · simp [p,h]
      rw [norm_mul,norm_I,one_mul,p,← ofReal_natCast,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    exact (norm_le_norm_sub_add (Cesaro.partialS a n) (I*p n)).trans
      (add_le_add (hC (Set.mem_range_self n)) hu)
  have no (s : ℂ) (hs : Tendsto (Cesaro.partialS a) atTop (𝓝 s)) : False := by
    have h := (hs.sub asymptotic).div_const I
    apply oscillates _ (h.congr ?_)
    intro n
    simp
  have bound (n : ℕ) : (n : ℝ)*‖a n‖ ≤ 1 := by
    by_cases h : n = 0
    · simp [h]
    rw [a,ite_eq_right h,size (by positivity),mul_inv_cancel₀ (by positivity)]
  have notAbel (s : ℂ) : ¬ ((∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x : ℂ)^n)) ∧
      Tendsto (fun x : ℝ => ∑' n, a n * (x : ℂ)^n) (𝓝[<] 1) (𝓝 s)) :=
    fun h => no s (Littlewood.littlewood a s 1 bound h.1 h.2)
  exact ⟨bdd,no,notAbel,fun s h => notAbel s ((Cesaro.frobenius a s).1 h)⟩

end
end Arche.Lessons.Tauberian.Oscillating
