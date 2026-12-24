import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Integral

noncomputable def K (x t : ℝ) := exp (-t) * t^(x-1)

lemma conv {x : ℝ} (hx : 0 < x) : IntegrableOn (K x) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn (fun t : ℝ => t^(x-1)) (Ioo 0 1) :=
      by
        have area : (∫ t in Ioo (0:ℝ) 1, t^(x-1)) = 1/x := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hx.ne',
            sub_zero]
        by_contra hn
        rw [integral_undef hn] at area
        exact (one_div_pos.mpr hx).ne area
    apply hi.mono' (by unfold K; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := ht.1
    unfold K
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))
  · exact integrable_of_isBigO_exp_neg one_half_pos
      (continuousOn_id.neg.rexp.mul (continuousOn_id.rpow_const (by grind)))
      (Gamma_integrand_isLittleO (x-1)).isBigO

lemma pos {x : ℝ} (hx : 0 < x) : 0 < Gamma x := by
  rw [Gamma_eq_integral hx]
  have h : Ioi 0 ⊆ Function.support (K x) := by
    intro t ht
    change 0 < t at ht
    change exp (-t) * t^(x-1) ≠ 0
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (conv hx)).2
  · rw [inter_eq_self_of_subset_right h]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ exp (-t) * t^(x-1)
    positivity

lemma parts {x : ℝ} (hx : 0 < x) : Gamma (x+1) = x*Gamma x := by
  have hi := conv (show 0 < x+1 by positivity)
  unfold K at hi
  simp only [add_sub_cancel_right] at hi
  have hi' := (conv hx).const_mul x
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (a' := 0) (b' := 0)
    (u := fun t => t^x) (u' := fun t => x*t^(x-1))
    (v := fun t => -exp (-t)) (v' := fun t => exp (-t))
    (fun t ht => hasDerivAt_rpow_const (Or.inl (ne_of_gt ht)))
    (fun t _ => by simpa [Pi.neg_def] using (((hasDerivAt_id' t).neg.exp).neg))
    (by simpa only [Pi.mul_def, mul_comm] using hi)
    (by simpa only [Pi.neg_def, IntegrableOn, Pi.mul_def, K, mul_neg, ← mul_assoc, mul_comm, mul_left_comm] using hi'.neg)
    (by
      have c : Continuous (fun t : ℝ => t^x * -exp (-t)) := by fun_prop
      simpa [Pi.mul_def, zero_rpow hx.ne'] using c.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto)
    (by simpa [Pi.mul_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero x 1 one_pos).neg)
  rw [Gamma_eq_integral (by positivity : 0 < x+1), Gamma_eq_integral hx, add_sub_cancel_right]
  simp only [mul_neg, integral_neg, sub_zero, zero_sub, neg_neg] at h
  rw [← integral_const_mul]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

lemma one : Gamma 1 = 1 := by
  rw [Gamma_eq_integral one_pos]
  simpa only [sub_self, rpow_zero, mul_one] using! integral_exp_neg_Ioi_zero

lemma fact (n : ℕ) : Gamma (n+1) = n.factorial := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one]
  | succ n ih => rw [Nat.cast_succ, parts (by positivity), ih, Nat.factorial_succ]; push_cast; rfl

lemma means {μ : Measure ℝ} {p q r : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (ip : Integrable p μ) (iq : Integrable q μ) (ir : Integrable r μ)
    (hp : 0 < ∫ t, p t ∂μ) (hq : 0 < ∫ t, q t ∂μ)
    (hm : ∀ᵐ t ∂μ, 0 < p t ∧ 0 < q t ∧ r t = p t ^ a * q t ^ b) :
    (∫ t, r t ∂μ) ≤ (∫ t, p t ∂μ)^a * (∫ t, q t ∂μ)^b := by
  let A := ∫ t, p t ∂μ
  let B := ∫ t, q t ∂μ
  change 0 < A at hp
  change 0 < B at hq
  have cmp : (fun t => r t / (A^a * B^b)) ≤ᵐ[μ]
      fun t => a * (p t / A) + b * (q t / B) := by
    filter_upwards [hm] with t ht
    obtain ⟨h,k,e⟩ := ht
    have m := geom_mean_le_arith_mean2_weighted ha hb (div_pos h hp).le (div_pos k hq).le hab
    rw [div_rpow h.le hp.le, div_rpow k.le hq.le, div_mul_div_comm] at m
    simpa only [e] using m
  have h := integral_mono_ae (ir.div_const _) (((ip.div_const A).const_mul a).add
    ((iq.div_const B).const_mul b)) cmp
  simp only [Pi.add_apply] at h
  rw [integral_div, integral_add ((ip.div_const A).const_mul a) ((iq.div_const B).const_mul b),
    integral_const_mul, integral_const_mul, integral_div, integral_div] at h
  change (∫ t, r t ∂μ) / (A^a * B^b) ≤ a * (A/A) + b * (B/B) at h
  rw [div_self hp.ne', div_self hq.ne', mul_one, mul_one, hab, div_le_one (by positivity)] at h
  exact h

lemma mix {w t x y a b : ℝ} (hw : 0 < w) (ht : 0 < t) (hab : a+b = 1) :
    w * t^(a*x+b*y-1) = (w*t^(x-1))^a * (w*t^(y-1))^b := by
  rw [mul_rpow hw.le (by positivity), mul_rpow hw.le (by positivity),
    ← rpow_mul ht.le, ← rpow_mul ht.le, mul_mul_mul_comm, ← rpow_add hw,
    hab, rpow_one, ← rpow_add ht]
  congr 2
  linarith

/-- ana.gamma.integral.proof, including factorials and the multiplicative convexity bound. -/
theorem integral :
    (∀ x > 0, IntegrableOn (K x) (Ioi 0) ∧ Gamma x = ∫ t in Ioi 0, K x t) ∧
    (∀ x > 0, 0 < Gamma x) ∧ (∀ x > 0, Gamma (x+1) = x*Gamma x) ∧
    Gamma 1 = 1 ∧ (∀ n : ℕ, Gamma (n+1) = n.factorial) ∧
    ∀ x y l : ℝ, 0 < x → 0 < y → 0 ≤ l → l ≤ 1 →
      Gamma ((1-l)*x+l*y) ≤ Gamma x ^ (1-l) * Gamma y ^ l := by
  refine ⟨fun _ h => ⟨conv h, Gamma_eq_integral h⟩, fun _ h => pos h,
    fun _ h => parts h, one, fact, ?_⟩
  intro x y l hx hy hl hu
  have hz : 0 < (1-l)*x+l*y := (convex_Ioi (0:ℝ)) hx hy (sub_nonneg.mpr hu) hl (sub_add_cancel 1 l)
  have p := pos hx
  have q := pos hy
  rw [Gamma_eq_integral hx] at p ⊢
  rw [Gamma_eq_integral hy] at q ⊢
  rw [Gamma_eq_integral hz]
  apply means (sub_nonneg.mpr hu) hl (sub_add_cancel 1 l) (conv hx) (conv hy) (conv hz) p q
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  unfold K
  exact ⟨by positivity, by positivity, mix (exp_pos _) ht (sub_add_cancel 1 l)⟩

end Arche.Lessons.GammaFunction.Integral
