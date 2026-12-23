import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Sine

noncomputable def D (j : ℕ) (t : ℝ) := 2*t/(t^2-(j+1)^2)
noncomputable def F (j : ℕ) (t : ℝ) := 1-t^2/(j+1)^2
noncomputable def P (x : ℝ) (n : ℕ) := π*x*∏ j ∈ Finset.range n, F j x

lemma gap (j : ℕ) {t : ℝ} (a : 0 ≤ t) (b : t < 1) :
    t^2 < ((j:ℝ)+1)^2 := by
  have : 0 ≤ (j:ℝ) := by positivity
  gcongr
  linarith

lemma positive (j : ℕ) {t : ℝ} (a : 0 ≤ t) (b : t < 1) : 0 < F j t :=
  sub_pos.mpr ((div_lt_one (by positivity)).2 (gap j a b))

lemma cotSum {x : ℝ} (h : 0 < x) (k : x < 1) :
    HasSum (fun j => D j x) (π*cot (π*x)-1/x) := by
  have hz : (x:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have e : (n:ℝ) = x := by exact_mod_cast hn
    have a : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have b : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
  apply Complex.hasSum_ofReal.mp
  push_cast
  rw [cot_series_rep' hz]
  convert (summable_cotTerm hz).hasSum using 1
  ext1 j
  rw [cotTerm_identity hz]
  unfold D
  push_cast
  rw [sq_sub_sq]
  ring

lemma bound {x t : ℝ} (a : 0 ≤ t) (b : t ≤ x) (c : x < 1) (j : ℕ) :
    ‖D j t‖ ≤ ‖D j x‖ := by
  have d := gap j a (b.trans_lt c)
  have e := gap j (a.trans b) c
  simp only [D, norm_div, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two a),
    abs_of_nonneg (mul_nonneg zero_le_two (a.trans b)), abs_of_neg (sub_neg.mpr d),
    abs_of_neg (sub_neg.mpr e), neg_sub]
  have := sub_pos.mpr e
  have hx := a.trans b
  gcongr

lemma termInt {x : ℝ} (a : 0 < x) (b : x < 1) (j : ℕ) :
    (∫ t in (0:ℝ)..x, D j t) = log (F j x) := by
  have hc : ContinuousOn (D j) (Icc 0 x) := by
    exact (by fun_prop : Continuous (fun t : ℝ => 2*t)).continuousOn.div
      (by fun_prop) (fun t ht => (sub_neg.mpr (gap j ht.1 (ht.2.trans_lt b))).ne)
  have hf : Continuous (F j) := by unfold F; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := D j) a.le
    (hf.continuousOn.log (fun t ht => (positive j ht.1 (ht.2.trans_lt b)).ne'))
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt (fun y => log (F j y)) (D j t) t := by
    intro t ht
    have e := positive j ht.1.le (ht.2.trans b)
    have u := (sub_neg.mpr (gap j ht.1.le (ht.2.trans b))).ne
    unfold F at *
    convert (((hasDerivAt_id' t).pow 2).div_const (((j:ℝ)+1)^2) |>.const_sub 1).log e.ne' using 1
    unfold D
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    have w := (sub_pos.mpr (gap j ht.1.le (ht.2.trans b))).ne'
    field_simp
    ring
  simpa [show F j 0 = 1 by simp [F]] using hi hd
    (hc.intervalIntegrable_of_Icc a.le)

lemma base {x : ℝ} (a : 0 < x) (b : x < 1) :
    Tendsto (P x) atTop (𝓝 (sin (π*x))) := by
  let G := fun t => ∑' j, D j t
  have sm := (cotSum a b).summable.norm
  have hc : ∀ j, ContinuousOn (D j) (Icc 0 x) := by
    intro j
    unfold D
    exact (by fun_prop : Continuous (fun t : ℝ => 2*t)).continuousOn.div
      (by fun_prop) (fun t ht => (sub_neg.mpr (gap j ht.1 (ht.2.trans_lt b))).ne)
  have hg : ContinuousOn G (Icc 0 x) := continuousOn_tsum hc sm
    (fun j t ht => bound ht.1 ht.2 b j)
  have hi : HasSum (fun j => ∫ t in (0:ℝ)..x, D j t) (∫ t in (0:ℝ)..x, G t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => ‖D j x‖)
    · intro j
      rw [uIoc_of_le a.le]
      exact ((hc j).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro j
      rw [uIoc_of_le a.le]
      exact ae_of_all _ fun t ht => bound ht.1.le ht.2 b j
    · exact ae_of_all _ fun _ _ => sm
    · exact intervalIntegrable_const
    · rw [uIoc_of_le a.le]
      exact ae_of_all _ fun t ht => (cotSum ht.1 (ht.2.trans_lt b)).summable.hasSum
  have pos : ∀ t ∈ Icc 0 x, 0 < sinc (π*t) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|p
    · simp [← e]
    rw [sinc_of_ne_zero (by positivity)]
    exact div_pos (sin_pos_of_pos_of_lt_pi (by positivity)
      (mul_lt_of_lt_one_right pi_pos (ht.2.trans_lt b))) (by positivity)
  have der : ∀ t ∈ Ioo 0 x, HasDerivAt (fun y => log (sinc (π*y))) (G t) t := by
    intro t ht
    have p := ht.1
    have u := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos p)
      (mul_lt_of_lt_one_right pi_pos (ht.2.trans b))
    have v := (mul_pos pi_pos p).ne'
    have d := (hasDerivAt_id' t).const_mul π
    have z := (d.sin.div d v).log (div_ne_zero u.ne' v)
    unfold G
    rw [(cotSum p (ht.2.trans b)).tsum_eq, cot_eq_cos_div_sin]
    apply HasDerivAt.congr_of_eventuallyEq _ (f := fun y => log (sin (π*y)/(π*y)))
    · filter_upwards [lt_mem_nhds p] with y hy
      rw [sinc_of_ne_zero (mul_pos pi_pos hy).ne']
    · convert z using 1
      simp only [Pi.div_apply]
      field_simp
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le a.le
    ((continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn.log
      (fun t ht => (pos t ht).ne')) der (hg.intervalIntegrable_of_Icc a.le)
  change (∫ t in (0:ℝ)..x, G t) = log (sinc (π*x)) - log (sinc (π*0)) at eq
  simp only [ mul_zero, sinc_zero, log_one, sub_zero] at eq
  simp_rw [termInt a b, eq] at hi
  have lim := ((Real.continuous_exp.tendsto _).comp hi.tendsto_sum_nat).const_mul (π*x)
  change Tendsto (fun n => π*x * exp (∑ j ∈ Finset.range n, log (F j x))) atTop
    (𝓝 (π*x * exp (log (sinc (π*x))))) at lim
  simp_rw [exp_sum, exp_log (pos x ⟨a.le, le_rfl⟩),
    sinc_of_ne_zero (mul_pos pi_pos a).ne', mul_div_cancel₀ _ (mul_pos pi_pos a).ne',
    fun j => exp_log (positive j a.le b)] at lim
  exact lim

-- The symmetric product is built by adjoining its two endpoints.
noncomputable def Q (x : ℝ) (n : ℕ) :=
  ∏ j ∈ Finset.Icc (-(n:ℤ)) n, (x+j)

lemma endpoints (x : ℝ) (n : ℕ) :
    Q x (n+1) = Q x n * (x-(n+1)) * (x+(n+1)) := by
  have e : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
      insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Finset.Icc (-(n:ℤ)) n)) := by
    ext; simp; omega
  unfold Q
  rw [e, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
  push_cast
  ring

lemma symmetricProduct (x : ℝ) (n : ℕ) :
    P x n = π*(-1)^n/(n.factorial:ℝ)^2 * Q x n := by
  induction n with
  | zero => simp [P, Q]
  | succ n ih =>
    have e : P x (n+1) = P x n * F n x := by
      unfold P
      rw [Finset.prod_range_succ, ← mul_assoc]
    rw [e, ih, endpoints, Nat.factorial_succ, pow_succ]
    unfold F
    push_cast
    have h : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma shift (x : ℝ) (n : ℕ) :
    P (x+1) n * (x-n) = P x n * (x+n+1) := by
  have e : Q (x+1) n * (x-n) = Q x n * (x+n+1) := by
    induction n with
    | zero => simp [Q]; ring
    | succ n ih =>
      rw [endpoints, endpoints, Nat.cast_succ]
      linear_combination (x+n+2)*(x-(n+1))*ih
  rw [symmetricProduct, symmetricProduct, mul_assoc, mul_assoc, e]

lemma translate (x : ℝ) :
    Tendsto (P (x+1)) atTop (𝓝 (sin (π*(x+1)))) ↔
      Tendsto (P x) atTop (𝓝 (sin (π*x))) := by
  have t : Tendsto (fun n : ℕ => (x+n+1)/(x-n)) atTop (𝓝 (-1)) := by
    have d : Tendsto (fun n : ℕ => (n:ℝ)-x) atTop atTop :=
      by simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-x) (tendsto_natCast_atTop_atTop (R := ℝ)))
    have e := (tendsto_const_nhds (x := 2*x+1)).div_atTop d
    have l := (e.add_const 1).neg
    rw [zero_add] at l
    apply l.congr'
    filter_upwards [d.eventually (eventually_gt_atTop 0)] with n hn
    change 0 < (n:ℝ)-x at hn
    rw [show x-(n:ℝ) = -(n-x) by ring]
    field_simp
    ring
  rw [mul_add, mul_one, sin_add_pi]
  constructor
  · intro h
    have l := h.div t (by norm_num)
    rw [neg_div_neg_eq, div_one] at l
    apply l.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (-x))] with n hn
    rw [Pi.div_apply, div_div_eq_mul_div, shift, mul_div_cancel_right₀ _ (by linarith : x+n+1 ≠ 0)]
  intro h
  rw [← mul_neg_one]
  apply (h.mul t).congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop x)] with n hn
  rw [← mul_div_assoc, ← shift, mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_lt hn))]


lemma integerZero (z : ℤ) : Tendsto (P z) atTop (𝓝 (sin (π*z))) := by
  rw [mul_comm, sin_int_mul_pi]
  by_cases e : z = 0
  · unfold P
    simp [e]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop z.natAbs] with n hn
  have p := Int.natAbs_pos.mpr e
  have k : ((z.natAbs-1:ℕ):ℝ)+1 = |(z:ℝ)| := by
    rw [Nat.cast_sub p, Nat.cast_one, sub_add_cancel, Nat.cast_natAbs, Int.cast_abs]
  unfold P
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : z.natAbs-1 < n)), mul_zero]
  unfold F
  rw [k, sq_abs, div_self (by exact pow_ne_zero 2 (by exact_mod_cast e)), sub_self]

/-- ana.gamma.sine.proof -/
theorem sine (x : ℝ) : Tendsto (P x) atTop (𝓝 (sin (π*x))) := by
  by_cases h : Int.fract x = 0
  · have e := Int.fract_add_floor x
    rw [h, zero_add] at e
    rw [← e]
    exact integerZero _
  have all : ∀ z : ℤ, Tendsto (P (Int.fract x + z)) atTop (𝓝 (sin (π*(Int.fract x+z)))) := by
    intro z
    induction z using Int.induction_on with
    | zero => simpa using base (lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)) (Int.fract_lt_one x)
    | succ n ih =>
      push_cast at *
      rw [← add_assoc, translate]
      exact ih
    | pred n ih =>
      push_cast at *
      apply (translate _).mp
      simpa [← add_sub_assoc] using ih
  simpa using all ⌊x⌋

end Arche.Lessons.GammaFunction.Sine
