import Arche.Lessons.Inequalities.Means

namespace Arche.Lessons.InequalitiesTwo.PowerMeans
open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] {w x : ι → ℝ} {r s : ℝ}

/-- The mean with the exponent `r`, and the geometric mean for `r = 0`. -/
noncomputable def M (w x : ι → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then ∏ i, x i ^ w i else (∑ i, w i * x i ^ r) ^ (1/r)

lemma M_zero : M w x 0 = ∏ i, x i ^ w i := ite_eq_left rfl

lemma M_ne (hr : r ≠ 0) : M w x r = (∑ i, w i * x i ^ r) ^ (1/r) := ite_eq_right hr

lemma sum_pos' (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    0 < ∑ i, w i * y i := by
  have ne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  exact sum_pos (fun i _ => mul_pos (hw i) (hy i)) ne

lemma M_pos (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) (r : ℝ) :
    0 < M w x r := by
  by_cases hr : r = 0
  · rw [hr, M_zero]; exact prod_pos fun i _ => rpow_pos_of_pos (hx i) _
  · rw [M_ne hr]
    exact rpow_pos_of_pos (sum_pos' hw h1 fun i => rpow_pos_of_pos (hx i) _) _

lemma M_pow (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) (hr : r ≠ 0) :
    M w x r ^ r = ∑ i, w i * x i ^ r := by
  rw [M_ne hr, one_div,
    rpow_inv_rpow (sum_pos' hw h1 fun i => rpow_pos_of_pos (hx i) _).le hr]

lemma log_M_zero (hx : ∀ i, 0 < x i) : log (M w x 0) = ∑ i, w i * log (x i) := by
  rw [M_zero, log_prod fun i _ => (rpow_pos_of_pos (hx i) _).ne']
  exact sum_congr rfl fun i _ => log_rpow (hx i) _

/-- If all numbers are equal to `c`, every mean is `c`. -/
lemma M_const (h1 : ∑ i, w i = 1) {c : ℝ} (hc : 0 < c) (hx : ∀ i, x i = c) (r : ℝ) :
    M w x r = c := by
  by_cases hr : r = 0
  · rw [hr, M_zero]; simp_rw [hx]; rw [← rpow_sum_of_pos hc, h1, rpow_one]
  · rw [M_ne hr]; simp_rw [hx]
    rw [← sum_mul, h1, one_mul, one_div, rpow_rpow_inv hc.le hr]

lemma exists_ne (h : ¬ ∀ i j, x i = x j) (c : ℝ) : ∃ i, x i ≠ c := by
  by_contra! e
  exact h fun i j => (e i).trans (e j).symm

/-- Step 1, before the root is taken: the tangent of the exponential function. -/
lemma geometric_pow_lt (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    (h : ¬ ∀ i j, x i = x j) (hr : r ≠ 0) :
    M w x 0 ^ r < ∑ i, w i * x i ^ r := by
  have G := M_pos hw h1 hx 0
  let u := fun i => r * log (x i / M w x 0)
  have su : ∑ i, w i * u i = 0 := by
    have e (i) : w i * u i = r * (w i * log (x i)) - w i * (r * log (M w x 0)) := by
      simp only [u]; rw [log_div (hx i).ne' G.ne']; ring
    simp_rw [e]
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul, h1, log_M_zero hx]; ring
  have ex (i) : (x i / M w x 0) ^ r = exp (u i) := by
    rw [rpow_def_of_pos (div_pos (hx i) G)]; simp only [u]; rw [mul_comm]
  have one : 1 < ∑ i, w i * (x i / M w x 0) ^ r := by
    calc
      1 = ∑ i, w i * (1 + u i) := by simp_rw [mul_add]; rw [sum_add_distrib, su]; simp [h1]
      _ < ∑ i, w i * exp (u i) := by
        obtain ⟨j, hj⟩ := exists_ne h (M w x 0)
        refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left
          (Inequalities.Means.tangent _).1 (hw i).le) ⟨j, mem_univ j, ?_⟩
        refine mul_lt_mul_of_pos_left ((Inequalities.Means.tangent _).1.lt_of_ne ?_) (hw j)
        intro e
        have z := (Inequalities.Means.tangent _).2.mp e
        have z' := (mul_eq_zero.mp z).resolve_left hr
        have := eq_one_of_pos_of_log_eq_zero (div_pos (hx j) G) z'
        exact hj ((div_eq_one_iff_eq G.ne').mp this)
      _ = _ := by simp_rw [ex]
  simp_rw [div_rpow (hx _).le G.le, ← mul_div_assoc] at one
  rwa [← sum_div, one_lt_div (rpow_pos_of_pos G r)] at one

/-- Step 1. -/
lemma zero_lt (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    (h : ¬ ∀ i j, x i = x j) (hr : 0 < r) : M w x 0 < M w x r := by
  have e := geometric_pow_lt hw h1 hx h hr.ne'
  rw [← M_pow hw h1 hx hr.ne'] at e
  exact (rpow_lt_rpow_iff (M_pos hw h1 hx 0).le (M_pos hw h1 hx r).le hr).mp e

lemma lt_zero (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    (h : ¬ ∀ i j, x i = x j) (hr : r < 0) : M w x r < M w x 0 := by
  have e := geometric_pow_lt hw h1 hx h hr.ne
  rw [← M_pow hw h1 hx hr.ne] at e
  exact (rpow_lt_rpow_iff_of_neg (M_pos hw h1 hx 0) (M_pos hw h1 hx r) hr).mp e

/-- The function `h` of step 2: a power lies above its tangent at `1`. -/
lemma power_tangent {p z : ℝ} (hp : 1 < p) (hz : 0 < z) (z1 : z ≠ 1) :
    1 + p * (z - 1) < z ^ p := by
  let h := fun t : ℝ => t ^ p - 1 - p * (t - 1)
  have dh (t : ℝ) (ht : 0 < t) : HasDerivAt h (p * (t ^ (p-1) - 1)) t := by
    have e := ((hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).sub_const 1).sub
      (((hasDerivAt_id' t).sub_const 1).const_mul p)
    convert e using 1; ring
  have c (S : Set ℝ) (hS : S ⊆ Set.Ioi 0) : ContinuousOn h S :=
    fun t ht => (dh t (hS ht)).continuousAt.continuousWithinAt
  have pos : h 1 < h z := by
    rcases lt_or_gt_of_ne z1 with l | g
    · have a : StrictAntiOn h (Set.Ioc 0 1) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) (c _ fun t ht => ht.1)
        intro t ht
        rw [interior_Ioc] at ht
        rw [(dh t ht.1).deriv]
        exact mul_neg_of_pos_of_neg (by linarith)
          (sub_neg.mpr (rpow_lt_one ht.1.le ht.2 (by linarith)))
      exact a ⟨hz, l.le⟩ ⟨one_pos, le_rfl⟩ l
    · have a : StrictMonoOn h (Set.Ici 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _)
          (c _ fun t ht => lt_of_lt_of_le one_pos (Set.mem_Ici.mp ht))
        intro t ht
        rw [interior_Ici] at ht
        have ht' : 1 < t := ht
        rw [(dh t (by linarith)).deriv]
        exact mul_pos (by linarith) (sub_pos.mpr (one_lt_rpow ht' (by linarith)))
      exact a (Set.mem_Ici.mpr le_rfl) g.le g
  simp only [h, one_rpow, sub_self, mul_zero] at pos
  linarith

/-- Step 2. -/
lemma pos_lt (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    (h : ¬ ∀ i j, x i = x j) (hr : 0 < r) (hs : r < s) : M w x r < M w x s := by
  have R := M_pos hw h1 hx r
  have S := hr.trans hs
  let z := fun i => (x i / M w x r) ^ r
  have zp (i) : 0 < z i := rpow_pos_of_pos (div_pos (hx i) R) _
  have sz : ∑ i, w i * z i = 1 := by
    simp only [z]
    simp_rw [div_rpow (hx _).le R.le, ← mul_div_assoc]
    rw [← sum_div, ← M_pow hw h1 hx hr.ne', div_self (rpow_pos_of_pos R _).ne']
  have hp : 1 < s / r := (one_lt_div hr).mpr hs
  have ex (i) : z i ^ (s/r) = (x i / M w x r) ^ s := by
    simp only [z]
    rw [← rpow_mul (div_pos (hx i) R).le, mul_div_cancel₀ _ hr.ne']
  have weak (i) : 1 + s/r * (z i - 1) ≤ z i ^ (s/r) := by
    by_cases e : z i = 1
    · simp [e]
    · exact (power_tangent hp (zp i) e).le
  have one : 1 < ∑ i, w i * (x i / M w x r) ^ s := by
    calc
      1 = ∑ i, w i * (1 + s/r * (z i - 1)) := by
        have e (i) : w i * (1 + s/r * (z i - 1)) = w i + s/r * (w i * z i) - s/r * w i := by ring
        simp_rw [e]
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sz, h1]; ring
      _ < ∑ i, w i * z i ^ (s/r) := by
        obtain ⟨j, hj⟩ := exists_ne h (M w x r)
        refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (weak i) (hw i).le)
          ⟨j, mem_univ j, mul_lt_mul_of_pos_left (power_tangent hp (zp j) ?_) (hw j)⟩
        intro e
        have q := div_pos (hx j) R
        have : x j / M w x r = 1 := (rpow_left_inj q.le one_pos.le hr.ne').mp (by rw [one_rpow]; exact e)
        exact hj ((div_eq_one_iff_eq R.ne').mp this)
      _ = _ := by simp_rw [ex]
  simp_rw [div_rpow (hx _).le R.le, ← mul_div_assoc] at one
  rw [← sum_div, one_lt_div (rpow_pos_of_pos R s), ← M_pow hw h1 hx S.ne'] at one
  exact (rpow_lt_rpow_iff R.le (M_pos hw h1 hx s).le S).mp one

/-- The means of the reciprocals. -/
lemma M_inv (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) (hr : r ≠ 0) :
    M w x r = (M w (fun i => (x i)⁻¹) (-r))⁻¹ := by
  rw [M_ne hr, M_ne (neg_ne_zero.mpr hr)]
  have e (i) : (x i)⁻¹ ^ (-r) = x i ^ r := by
    rw [inv_rpow (hx i).le, rpow_neg (hx i).le, inv_inv]
  simp_rw [e]
  rw [div_neg, rpow_neg (sum_pos' hw h1 fun i => rpow_pos_of_pos (hx i) _).le, inv_inv]

/-- Step 3, the strict case. -/
lemma strict (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    (h : ¬ ∀ i j, x i = x j) (hs : r < s) : M w x r < M w x s := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rcases lt_trichotomy s 0 with h' | rfl | h'
    · rw [M_inv hw h1 hx hr.ne, M_inv hw h1 hx h'.ne]
      have hx' (i) : 0 < (x i)⁻¹ := inv_pos.mpr (hx i)
      refine (inv_lt_inv₀ (M_pos hw h1 hx' _) (M_pos hw h1 hx' _)).mpr
        (pos_lt hw h1 hx' (fun e => h fun i j => inv_injective (e i j))
          (neg_pos.mpr h') (neg_lt_neg hs))
    · exact lt_zero hw h1 hx h hr
    · exact (lt_zero hw h1 hx h hr).trans (zero_lt hw h1 hx h h')
  · exact zero_lt hw h1 hx h hs
  · exact pos_lt hw h1 hx h hr hs

/-- Step 4: the limit at the exponent zero is a derivative. -/
lemma tendsto_zero (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    Tendsto (M w x) (𝓝[≠] 0) (𝓝 (M w x 0)) := by
  let φ := fun r : ℝ => log (∑ i, w i * x i ^ r)
  have φ0 : φ 0 = 0 := by simp [φ, h1]
  have d : HasDerivAt φ (log (M w x 0)) 0 := by
    have a : HasDerivAt (fun r : ℝ => ∑ i, w i * x i ^ r) (∑ i, w i * log (x i)) 0 := by
      have e := HasDerivAt.fun_sum (u := univ) (x := (0:ℝ)) fun i _ =>
        ((hasStrictDerivAt_const_rpow (hx i) (0:ℝ)).hasDerivAt.const_mul (w i))
      simpa using e
    have b := a.log (by simp [h1])
    rw [log_M_zero hx]
    simpa [h1] using b
  have t := (continuous_exp.tendsto _).comp d.tendsto_slope
  rw [exp_log (M_pos hw h1 hx 0)] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  simp only [Function.comp, slope_def_field, φ0, sub_zero]
  rw [M_ne hr', rpow_def_of_pos (sum_pos' hw h1 fun i => rpow_pos_of_pos (hx i) _)]
  congr 1; ring

/-- Step 5, the greatest number. -/
lemma tendsto_top [Nonempty ι] (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    Tendsto (M w x) atTop (𝓝 (univ.sup' univ_nonempty x)) := by
  obtain ⟨m, -, hm⟩ := exists_mem_eq_sup' univ_nonempty x
  have top (i) : x i ≤ x m := hm ▸ le_sup' x (mem_univ i)
  rw [hm]
  have low : Tendsto (fun r : ℝ => w m ^ (1/r) * x m) atTop (𝓝 (x m)) := by
    have a : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have b := ((continuous_const_rpow (hw m).ne').tendsto 0).comp a
    simpa using b.mul_const (x m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have e : w m * x m ^ r ≤ ∑ i, w i * x i ^ r :=
      single_le_sum (f := fun i => w i * x i ^ r)
        (fun i _ => (mul_pos (hw i) (rpow_pos_of_pos (hx i) _)).le) (mem_univ m)
    rw [M_ne hr.ne']
    refine le_trans (le_of_eq ?_) (rpow_le_rpow
      (mul_pos (hw m) (rpow_pos_of_pos (hx m) _)).le e (one_div_pos.mpr hr).le)
    rw [mul_rpow (hw m).le (rpow_pos_of_pos (hx m) _).le, one_div, rpow_rpow_inv (hx m).le hr.ne']
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have e : ∑ i, w i * x i ^ r ≤ x m ^ r := by
      calc
        _ ≤ ∑ i, w i * x m ^ r := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (rpow_le_rpow (hx i).le (top i) hr.le) (hw i).le
        _ = _ := by rw [← sum_mul, h1, one_mul]
    rw [← M_pow hw h1 hx hr.ne'] at e
    exact (rpow_le_rpow_iff (M_pos hw h1 hx r).le (hx m).le hr).mp e

/-- Step 5, the least number, by reciprocals. -/
lemma tendsto_bot [Nonempty ι] (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    Tendsto (M w x) atBot (𝓝 (univ.inf' univ_nonempty x)) := by
  have hx' (i) : 0 < (x i)⁻¹ := inv_pos.mpr (hx i)
  have t := (tendsto_top hw h1 hx').comp tendsto_neg_atBot_atTop
  obtain ⟨m, -, hm⟩ := exists_mem_eq_inf' univ_nonempty x
  have bot (i) : x m ≤ x i := hm ▸ inf'_le x (mem_univ i)
  have e : univ.sup' univ_nonempty (fun i => (x i)⁻¹) = (univ.inf' univ_nonempty x)⁻¹ := by
    rw [hm]
    exact le_antisymm (sup'_le _ _ fun i _ => inv_anti₀ (hx m) (bot i))
      (le_sup' (fun i => (x i)⁻¹) (mem_univ m))
  rw [e] at t
  have t' := t.inv₀ (by rw [hm]; exact (hx' m).ne')
  rw [inv_inv] at t'
  refine t'.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with r hr
  exact (M_inv hw h1 hx hr.ne).symm

/-- ana.inequalities-two.power-means.proof. Parts (a) and (b). -/
theorem power_means [Nonempty ι] (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hx : ∀ i, 0 < x i) :
    (∀ r s, r < s → M w x r ≤ M w x s ∧ (M w x r = M w x s ↔ ∀ i j, x i = x j)) ∧
    Tendsto (M w x) (𝓝[≠] 0) (𝓝 (M w x 0)) ∧
    Tendsto (M w x) atTop (𝓝 (univ.sup' univ_nonempty x)) ∧
    Tendsto (M w x) atBot (𝓝 (univ.inf' univ_nonempty x)) := by
  refine ⟨fun r s hs => ?_, tendsto_zero hw h1 hx, tendsto_top hw h1 hx, tendsto_bot hw h1 hx⟩
  by_cases h : ∀ i j, x i = x j
  · obtain ⟨k⟩ := ‹Nonempty ι›
    have e (t) := M_const h1 (hx k) (fun i => h i k) t
    rw [e r, e s]
    exact ⟨le_rfl, iff_of_true rfl h⟩
  · have l := strict hw h1 hx h hs
    exact ⟨l.le, iff_of_false l.ne h⟩

/-- The example in the statement: the four means of `1` and `4` with equal weights. -/
theorem one_four :
    M ![1/2, 1/2] ![1, 4] (-1) = 1.6 ∧ M ![1/2, 1/2] ![1, 4] 0 = 2 ∧
    M ![1/2, 1/2] ![1, 4] 1 = 2.5 ∧ M ![1/2, 1/2] ![1, 4] 2 = √8.5 ∧
    2.915 < √8.5 ∧ √8.5 < 2.916 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [M_ne (by norm_num)]; norm_num [Fin.sum_univ_two, rpow_neg_one]
  · rw [M_zero]; simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_rpow,
      one_mul]
    rw [← sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
  · rw [M_ne (by norm_num)]; norm_num [Fin.sum_univ_two]
  · rw [M_ne (by norm_num), sqrt_eq_rpow]; norm_num [Fin.sum_univ_two]
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

end Arche.Lessons.InequalitiesTwo.PowerMeans
