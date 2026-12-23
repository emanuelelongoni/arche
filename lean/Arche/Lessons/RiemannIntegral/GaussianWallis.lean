import Mathlib

open MeasureTheory Set Real Filter Topology intervalIntegral
noncomputable section
namespace Arche.Lessons.RiemannIntegral.GaussianWallis

private def bell (x : ℝ) := exp (-(x^2))
private lemma cont : Continuous bell := by unfold bell; fun_prop

private def H (x : ℝ) := ∫ t in (0:ℝ)..x, bell t

private lemma evenArea (x : ℝ) : (∫ t in -x..x, bell t) = 2 * H x := by
  have e := integral_comp_neg (a := 0) (b := x) bell
  simp [bell] at e
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable (-x) 0)
    (cont.intervalIntegrable 0 x)]
  unfold H bell
  rw [← e, two_mul]

private def I (n : ℕ) := ∫ u in (0:ℝ)..π/2, cos u ^ n

private lemma sine (n : ℕ) : I n = ∫ u in (0:ℝ)..π/2, sin u ^ n := by
  simpa [I,sin_pi_div_two_sub] using integral_comp_sub_left (a := 0) (b := π/2)
    (fun u => sin u ^ n) (π/2)

private lemma cp {u : ℝ} (h : u ∈ Icc 0 (π/2)) : 0 ≤ cos u :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos], h.2⟩

private lemma posI (n : ℕ) : 0 ≤ I n :=
  intervalIntegral.integral_nonneg (by positivity) fun _ h => pow_nonneg (cp h) _

private lemma decr (n : ℕ) : I (n+1) ≤ I n := by
  apply integral_mono_on (by positivity) ((continuous_cos.pow _).intervalIntegrable _ _)
    ((continuous_cos.pow _).intervalIntegrable _ _)
  intro u hu
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (cp hu) _) (cos_le_one _)

private lemma invariant (n : ℕ) : (n+1:ℝ)*I n*I (n+1) = π/2 := by
  induction n with
  | zero => simp [I,integral_cos]
  | succ n ih =>
    have recu : I (n+2) = (n+1:ℝ)/(n+2)*I n := by
      simpa [I] using integral_cos_pow (a := 0) (b := π/2) n
    rw [recu, ← ih]
    push_cast
    field_simp
    ring

private lemma ratio (a b : ℝ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)/(a*n+b)) atTop (𝓝 (1/a)) := by
  have z : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := a)).add z) (by simpa using ha)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 1/(a+b/n) = _
  rw [show a+b/n = (a*n+b)/n by rw [add_div,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)],
    div_div_eq_mul_div,one_mul]

private lemma size : Tendsto (fun n : ℕ => √(n:ℝ)*I n) atTop (𝓝 (√(π/2))) := by
  have low := (ratio 1 1 one_ne_zero).mul_const (π/2)
  rw [div_one,one_mul] at low
  have lim : Tendsto (fun n : ℕ => (n:ℝ)*I n^2) atTop (𝓝 (π/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (Eventually.of_forall fun n => ?_) ?_
    · change (n:ℝ)/(1*n+1)*(π/2) ≤ _
      rw [← invariant n,one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (decr n)
        (show 0 ≤ (n:ℝ)*(n+1)*I n by have := posI n; positivity)
      nlinarith only [this]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      change (m.succ:ℝ)*I (m+1)^2 ≤ π/2
      rw [← invariant m,Nat.cast_succ]
      have := mul_le_mul_of_nonneg_right (decr m)
        (show 0 ≤ (m+1:ℝ)*I (m+1) by have := posI (m+1); positivity)
      nlinarith only [this]
  exact lim.sqrt.congr (fun n => by rw [sqrt_mul (by positivity),sqrt_sq (posI n)])

private lemma lower (n : ℕ) :
    (∫ t in (0:ℝ)..1, (1-t^2)^n) = I (2*n+1) := by
  have h := integral_comp_mul_deriv (a := 0) (b := π/2) (f := sin) (f' := cos)
    (g := fun t => (1-t^2)^n) (fun u _ => hasDerivAt_sin u)
    continuous_cos.continuousOn (by fun_prop)
  rw [sin_zero,sin_pi_div_two] at h
  rw [← h]
  apply integral_congr
  intro u _
  simp only [Function.comp_apply]
  rw [show 1 - sin u ^ 2 = cos u ^ 2 by linarith [sin_sq_add_cos_sq u],
    pow_succ _ (2*n), pow_mul]

private lemma upper (n : ℕ) (hn : 2 ≤ n) :
    (∫ t in (0:ℝ)..1, ((1+t^2)⁻¹)^n) ≤ I (2*n-2) := by
  have c (u : ℝ) (hu : u ∈ uIcc 0 (π/4)) : cos u ≠ 0 := by
    rw [uIcc_of_le (by positivity)] at hu
    exact (cos_pos_of_mem_Ioo ⟨by linarith [hu.1,pi_pos],by linarith [hu.2,pi_pos]⟩).ne'
  have h := integral_comp_mul_deriv (a := 0) (b := π/4) (f := tan)
    (f' := fun u => 1/cos u^2) (g := fun t => ((1+t^2)⁻¹)^n)
    (fun u hu => hasDerivAt_tan (c u hu))
    (continuousOn_const.div (continuous_cos.pow 2).continuousOn
      (fun u hu => pow_ne_zero 2 (c u hu))) (by fun_prop (disch := intro t; positivity))
  rw [tan_zero,tan_pi_div_four] at h
  rw [← h]
  calc
    _ = ∫ u in (0:ℝ)..π/4, cos u ^ (2*n-2) := by
      apply integral_congr
      intro u hu
      simp only [Function.comp_apply]
      rw [inv_one_add_tan_sq (c u hu), ← pow_mul,
        ← div_eq_mul_one_div, div_eq_iff (pow_ne_zero 2 (c u hu)), ← pow_add,
        Nat.sub_add_cancel (by omega)]
    _ ≤ _ := by
      apply integral_mono_interval le_rfl (by positivity) (by linarith [pi_pos]) _
        ((continuous_cos.pow _).intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact pow_nonneg (cp ⟨hu.1.le,hu.2⟩) _

private lemma bounds (n : ℕ) (hn : 2 ≤ n) :
    √(n:ℝ)*I (2*n+1) ≤ H √(n:ℝ) ∧ H √(n:ℝ) ≤ √(n:ℝ)*I (2*n-2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have changeVar : H √(n:ℝ) = √(n:ℝ)*(∫ t in (0:ℝ)..1, exp (-(t^2))^n) := by
    have e := integral_comp_mul_left (a := 0) (b := 1) bell
      (by positivity : √(n:ℝ) ≠ 0)
    simp only [bell,mul_pow,sq_sqrt hn'.le,mul_zero,mul_one,smul_eq_mul] at e
    simp_rw [← exp_natCast_mul,mul_neg]
    unfold H bell
    rw [e, ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  rw [changeVar, ← lower]
  have ci : IntervalIntegrable (fun t : ℝ => exp (-(t^2))^n) volume 0 1 :=
    (cont.pow n).intervalIntegrable _ _
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) ci
    intro t ht
    exact pow_le_pow_left₀ (by nlinarith [ht.1,ht.2])
      (by linarith [add_one_le_exp (-(t^2))]) _
  · apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    refine le_trans ?_ (upper n hn)
    apply integral_mono_on zero_le_one ci
      (Continuous.intervalIntegrable (by fun_prop (disch := intro t; positivity)) _ _)
    intro t _
    rw [exp_neg]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
      (by positivity : 0 < 1+t^2) (by linarith [add_one_le_exp (t^2)]) |>.trans_eq
        (one_div _ ) |>.trans' (one_div _).symm.le) _

private lemma scale (k : ℕ → ℕ) (b : ℝ) (hk : Tendsto k atTop atTop)
    (e : ∀ᶠ n in atTop, (k n:ℝ) = 2*n+b) :
    Tendsto (fun n : ℕ => √(n:ℝ)*I (k n)) atTop (𝓝 (√π/2)) := by
  have l := (ratio 2 b (by norm_num)).sqrt.mul (size.comp hk)
  rw [← sqrt_mul (by norm_num), show 1/2*(π/2) = π/4 by ring,
    sqrt_div pi_pos.le,show √(4:ℝ) = 2 by norm_num] at l
  apply l.congr'
  filter_upwards [e,hk.eventually (eventually_gt_atTop 0)] with n en hn
  simp only [Function.comp_apply,← en,sqrt_div (Nat.cast_nonneg n)]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- ana.integral.gaussian.proof-by-wallis -/
theorem gaussian : Tendsto (fun x : ℝ => ∫ t in -x..x, exp (-(t^2))) atTop (𝓝 (√π)) := by
  have low := scale (fun n => 2*n+1) 1
    (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
    (Eventually.of_forall fun n => by push_cast; ring)
  have high := scale (fun n => 2*n-2) (-2)
    (tendsto_atTop_mono' atTop (by filter_upwards [eventually_ge_atTop 2] with n hn; dsimp; omega)
      tendsto_id)
    (by filter_upwards [eventually_ge_atTop 2] with n hn
        rw [Nat.cast_sub (by omega)]; push_cast; ring)
  have mono : Monotone H := by
    intro a b hab
    unfold H
    rw [← integral_add_adjacent_intervals (cont.intervalIntegrable 0 a)
      (cont.intervalIntegrable a b)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab (fun t _ => (exp_pos _).le))
  have lim : Tendsto H atTop (𝓝 (√π/2)) := by
    apply (tendsto_iff_tendsto_subseq_of_monotone mono
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
      ((eventually_ge_atTop 2).mono fun n hn => (bounds n hn).1)
      ((eventually_ge_atTop 2).mono fun n hn => (bounds n hn).2)
  have l := lim.const_mul 2
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at l
  exact l.congr fun x => (evenArea x).symm

end Arche.Lessons.RiemannIntegral.GaussianWallis
