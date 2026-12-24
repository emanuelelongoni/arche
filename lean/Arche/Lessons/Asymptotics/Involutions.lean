import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.Involutions
noncomputable section

def R (n : ℕ) := √((n : ℝ) + 1/4) - 1/2
def H (n : ℕ) (x : ℝ) := n * log (1+x) - x^2/2

lemma root (n : ℕ) : R n * (1 + R n) = n := by
  unfold R
  nlinarith [sq_sqrt (show (0:ℝ) ≤ n + 1/4 by positivity)]

lemma nonneg (n : ℕ) : 0 ≤ R n := by
  unfold R
  nlinarith [sq_sqrt (show (0:ℝ) ≤ n + 1/4 by positivity),
    sqrt_nonneg ((n : ℝ)+1/4)]

lemma grow : Tendsto R atTop atTop :=
  by
    unfold R
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ (tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

lemma first (n : ℕ) {x : ℝ} (hx : -1 < x) :
    deriv (H n) x = n / (1+x) - x := by
  have h := ((((hasDerivAt_id' x).const_add 1).log (by linarith)).const_mul (n:ℝ)).sub
    (((hasDerivAt_id' x).fun_pow 2).div_const 2)
  unfold H
  convert h.deriv using 1
  norm_num
  ring

lemma second (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 2 (H n) x = -(n:ℝ)/(1+x)^2 - 1 := by
  have he : deriv (H n) =ᶠ[𝓝 x] fun y => n / (1+y) - y := by
    filter_upwards [lt_mem_nhds hx] with y hy using first n hy
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have h := ((hasDerivAt_const x (n:ℝ)).div ((hasDerivAt_id' x).const_add 1) (by linarith)).sub (hasDerivAt_id' x)
  convert h.deriv using 1
  ring

lemma expansion (n : ℕ) (u : ℝ) (hu : -1 < R n + u) :
    ∃ v : ℝ, |v| ≤ |u| ∧ -1 < R n + v ∧
      H n (R n+u) - H n (R n) = (-(n:ℝ)/(1+R n+v)^2 - 1)*u^2/2 := by
  by_cases h : R n = R n + u
  · have : u = 0 := by linarith
    subst u
    exact ⟨0,le_rfl,hu,by simp⟩
  have sub : ∀ t ∈ uIcc (R n) (R n+u), -1 < t :=
    fun t ht => lt_of_lt_of_le (lt_min (by linarith [nonneg n]) hu) ht.1
  have hd : ContDiffOn ℝ (↑(1:ℕ)+1) (H n) (uIcc (R n) (R n+u)) := by
    unfold H
    have hn : ∀ x ∈ uIcc (R n) (R n+u), 1+x ≠ 0 := fun x hx => by linarith [sub x hx]
    fun_prop (disch := assumption)
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hd
  have ht' := uIoo_subset_uIcc_self ht
  have h1 : deriv (H n) (R n) = 0 := by
    rw [first n (by linarith [nonneg n]), sub_eq_zero, div_eq_iff (by linarith [nonneg n])]
    exact (root n).symm
  have hc : ContDiffAt ℝ (↑(0+1:ℕ)) (H n) (R n) := by
    unfold H
    have : 1 + R n ≠ 0 := by linarith [nonneg n]
    fun_prop
  rw [taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) hc left_mem_uIcc] at he
  norm_num [iteratedDeriv_one,h1,Nat.factorial,second n (sub t ht')] at he
  refine ⟨t-R n,?_,by simpa using sub t ht',?_⟩
  · simpa [Real.dist_eq, abs_sub_comm (R n) t] using Real.dist_left_le_of_mem_uIcc ht'
  · rw [show 1+R n+(t-R n) = 1+t by ring]
    exact he

def bell (n : ℕ) (u : ℝ) :=
  if -1 < R n + u then exp (H n (R n+u) - H n (R n)) else 0

lemma bound (n : ℕ) (u : ℝ) : ‖bell n u‖ ≤ exp (-(1/2)*u^2) := by
  unfold bell
  split_ifs with h
  · obtain ⟨v,_,_,he⟩ := expansion n u h
    rw [Real.norm_of_nonneg (exp_pos _).le, he, exp_le_exp]
    have hq : -(n:ℝ)/(1+R n+v)^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp) (sq_nonneg _)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg u)]
  · rw [norm_zero]; exact (exp_pos _).le

lemma pointwise (u : ℝ) : Tendsto (fun n => bell n u) atTop (𝓝 (exp (-1*u^2))) := by
  have he : ∀ n : ℕ, ∃ v : ℝ, |v| ≤ |u| ∧ (-1 < R n + u →
      H n (R n+u) - H n (R n) = (-(n:ℝ)/(1+R n+v)^2 - 1)*u^2/2) := by
    intro n
    by_cases h : -1 < R n + u
    · obtain ⟨v,hv,_,eq⟩ := expansion n u h
      exact ⟨v,hv,fun _ => eq⟩
    · exact ⟨u,le_rfl,fun t => (h t).elim⟩
  choose v hv eq using he
  have hR : Tendsto (fun n => (1:ℝ) / R n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have hvR : Tendsto (fun n => v n / R n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := |u|)).div_atTop grow)
    filter_upwards with n
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (nonneg n)]
    exact div_le_div_of_nonneg_right (hv n) (nonneg n)
  have ratio : Tendsto (fun n : ℕ => -(n:ℝ)/(1+R n+v n)^2) atTop (𝓝 (-1)) := by
    have H := ((hR.add_const 1).neg).div (((hR.add_const 1).add hvR).pow 2) (by norm_num)
    norm_num only [zero_add, add_zero, one_pow, div_one] at H
    apply H.congr'
    filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply]
    rw [← root n]
    rw [show 1 / R n + 1 + v n / R n = (1 + R n + v n)/R n by field_simp,
      show 1 / R n + 1 = (1 + R n)/R n by field_simp, div_pow]
    rw [div_div_eq_mul_div]
    field_simp
  have H := (((ratio.sub_const 1).mul_const (u^2)).div_const 2).rexp
  rw [show ((-1:ℝ)-1)*u^2/2 = -1*u^2 by ring] at H
  apply H.congr'
  filter_upwards [grow.eventually (eventually_gt_atTop (-1-u))] with n hn
  have hu : -1 < R n + u := by linarith
  rw [bell, ite_eq_left hu, eq n hu]

/-- ana.asymptotics.involutions.proof, step 2, the positive side of the integral. -/
theorem positiveSide :
    Tendsto (fun n : ℕ => exp (-H n (R n)) *
      ∫ x in Ioi (-1 : ℝ), (1+x)^n * exp (-x^2/2)) atTop (𝓝 (√π)) := by
  have Hlim : Tendsto (fun n => ∫ u, bell n u) atTop (𝓝 (∫ u : ℝ, exp (-1*u^2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => exp (-(1/2)*u^2))
    · filter_upwards with n
      apply Measurable.aestronglyMeasurable
      unfold bell H
      apply Measurable.ite (by measurability) <;> fun_prop
    · exact Eventually.of_forall fun n => Eventually.of_forall (bound n)
    · exact integrable_exp_neg_mul_sq (by norm_num)
    · exact Eventually.of_forall pointwise
  rw [integral_gaussian,div_one] at Hlim
  apply Hlim.congr
  intro n
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_left_eq_self _ (R n)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : -1 < R n + u
  · rw [bell, ite_eq_left hu, indicator_of_mem (show R n + u ∈ Ioi (-1:ℝ) from hu)]
    have he : 0 < 1+(R n+u) := by linarith
    rw [show H n (R n+u) - H n (R n) = -H n (R n) +
      (n * log (1+(R n+u)) + (-(R n+u)^2/2)) by unfold H; ring,
      exp_add, exp_add, exp_natCast_mul, exp_log he]
  · rw [bell, ite_eq_right hu, indicator_of_notMem hu]

/-- ana.asymptotics.involutions.proof, step 3, reflection and Gaussian domination. -/
theorem negativeSide :
    Tendsto (fun n : ℕ => exp (-H n (R n)) *
      ∫ x in Iio (-1 : ℝ), (1+x)^n * exp (-x^2/2)) atTop (𝓝 0) := by
  let G := fun u : ℝ => exp (-(1/2)*(2+u)^2)
  have hi : Integrable G := by
    exact (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).comp_add_left 2
  have ht : Tendsto (fun n => exp (-2 * R n) * ∫ u, G u) atTop (𝓝 0) := by
    have Ht := tendsto_exp_atBot.comp (grow.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
    simpa using Ht.mul_const (∫ u, G u)
  apply squeeze_zero_norm' _ ht
  filter_upwards with n
  let F := (Iio (-1 : ℝ)).indicator (fun x => exp (-H n (R n)) * ((1+x)^n * exp (-x^2/2)))
  rw [← integral_const_mul, ← integral_indicator measurableSet_Iio, ← integral_neg_eq_self F,
    ← integral_add_left_eq_self _ (2+R n), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards with u
  by_cases h : -1 < R n + u
  · have h' : -(2+R n+u) ∈ Iio (-1 : ℝ) := by simp; linarith
    have he : 0 < 1+(R n+u) := by linarith
    have hb := bound n u
    rw [bell, ite_eq_left h, Real.norm_of_nonneg (exp_pos _).le] at hb
    change ‖F (-(2+R n+u))‖ ≤ _
    unfold F
    rw [indicator_of_mem h']
    simp only [norm_mul, norm_pow, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_eq_abs, abs_of_neg (show 1 + -(2+R n+u) < 0 by linarith)]
    rw [show -(1 + -(2+R n+u)) = 1+(R n+u) by ring,
      ← exp_log he, ← exp_natCast_mul, ← exp_add, ← exp_add]
    unfold G
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [exp_le_exp] at hb
    unfold H at *
    linarith
  · have h' : -(2+R n+u) ∉ Iio (-1 : ℝ) := by simp; linarith
    change ‖F (-(2+R n+u))‖ ≤ _
    unfold F G
    rw [indicator_of_notMem h', norm_zero]
    positivity

/-- ana.asymptotics.involutions.proof, step 4, cancellation of the constant log correction. -/
theorem height :
    Tendsto (fun n : ℕ => H n (R n) -
      ((n:ℝ)/2 * log n - n/2 + √n - 1/4)) atTop (𝓝 0) := by
  let s := fun n : ℕ => √(n:ℝ)
  let A := fun n => 1 + R n - s n
  let y := fun n => A n / s n
  have hs : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto A atTop (𝓝 (1/2)) := by
    have Ht : Tendsto (fun n : ℕ => √((n:ℝ)+1/4) + s n) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_left (sqrt_nonneg _)) hs
    have h := ((tendsto_const_nhds (x := (1:ℝ)/4)).div_atTop Ht).const_add (1/2)
    rw [add_zero] at h
    apply h.congr
    intro n
    unfold A R s
    have hp : 0 < √((n:ℝ)+1/4) + √(n:ℝ) := by positivity
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hp.ne']
    nlinarith [sq_sqrt (show (0:ℝ) ≤ n + 1/4 by positivity), sq_sqrt (Nat.cast_nonneg n)]
  have hy : Tendsto y atTop (𝓝 0) := hA.div_atTop hs
  have hz : Tendsto (fun n : ℕ => (n:ℝ) * (-y n + y n^2/2 + log (1+y n))) atTop (𝓝 0) := by
    have Ht := ((hA.abs.pow 2).mul hy.abs).div (hy.abs.const_sub 1) (by norm_num)
    norm_num at Ht
    apply squeeze_zero_norm' _ Ht
    filter_upwards [hy.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)),
      eventually_gt_atTop 0] with n hn hn'
    have h := Real.abs_log_sub_add_sum_range_le (x := -y n) (by rwa [abs_neg]) 2
    norm_num [Finset.sum_range_succ, neg_sq] at h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
    have hsq : (n:ℝ) * |y n|^2 = |A n|^2 := by
      rw [sq_abs, sq_abs]
      unfold y s
      rw [div_pow, sq_sqrt (Nat.cast_nonneg _)]
      field_simp
    simp only [Pi.div_apply]
    rw [sq_abs (A n)] at hsq
    rw [← hsq, pow_succ |y n| 2]
    exact le_of_eq (by ring)
  have he := ((hz.add ((hA.mul (hA.const_sub 1)).div_const 2)).sub
    ((hA.pow 2).div_const 2)).add ((hA.sub_const (1/2)).div_const 2)
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < s n := by unfold s; positivity
  have hsq : s n ^ 2 = n := sq_sqrt (by positivity)
  have hx : 0 < 1 + R n := by linarith [nonneg n]
  have hl : log (1 + y n) = log (1 + R n) - log n / 2 := by
    rw [show 1+y n = (1+R n)/s n by unfold y A; field_simp; ring,
      log_div hx.ne' hp.ne']
    unfold s
    rw [Real.log_sqrt (by positivity)]
  have hr := root n
  change _ = H n (R n) - ((n:ℝ)/2 * log n - n/2 + s n - 1/4)
  simp only [hl, H]
  have hy1 : (n:ℝ)*y n = s n*A n := by rw [← hsq]; unfold y; field_simp
  have hy2 : (n:ℝ)*y n^2 = A n^2 := by rw [← hsq]; unfold y; field_simp
  have ha : s n*(A n-1/2) = A n*(1-A n)/2 := by unfold A; nlinarith
  have hdef : A n = 1+R n - s n := rfl
  linarith

lemma gaussInt (n : ℕ) : Integrable (fun x : ℝ => (1+x)^n * exp (-x^2/2)) := by
  simp_rw [add_comm (1:ℝ), add_pow, Finset.sum_mul]
  apply integrable_finsetSum
  intro i _
  have h := integrable_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
    (s := (i:ℝ)) (by linarith)
  apply (h.mul_const (↑(n.choose i):ℝ)).congr
  filter_upwards with x
  rw [Real.rpow_natCast, one_pow]
  ring_nf

/-- ana.asymptotics.involutions.proof, the asymptotic ratio for the Gaussian integral. -/
theorem integralRatio : Tendsto (fun n : ℕ =>
    ((1/√(2*π)) * ∫ x : ℝ, (1+x)^n * exp (-x^2/2)) /
    ((1/√2) * ((n:ℝ)/exp 1)^((n:ℝ)/2) * exp (√n-1/4))) atTop (𝓝 1) := by
  have ht := positiveSide.add negativeSide
  rw [add_zero] at ht
  have h := (ht.mul height.rexp).div_const (√π)
  rw [exp_zero, mul_one, div_self (by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hπ : √(2*π) = √2 * √π := sqrt_mul (by norm_num) _
  have e := integral_add_compl (s := Ioi (-1:ℝ)) measurableSet_Ioi (gaussInt n)
  rw [compl_Ioi, integral_Iic_eq_integral_Iio] at e
  rw [← mul_add, e, mul_assoc, mul_comm (∫ x : ℝ, (1+x)^n * exp (-x^2/2)),
    ← mul_assoc, ← exp_add, hπ, rpow_def_of_pos (by positivity : 0 < (n:ℝ)/exp 1),
    log_div (by positivity) (exp_pos _).ne', log_exp]
  rw [show -H n (R n) + (H n (R n) - (n/2 * log n - n/2 + √n - 1/4)) =
    -((log n - 1) * (n/2) + (√n-1/4)) by ring, exp_neg, exp_add]
  field_simp

def G (x : ℝ) := exp (-x^2/2)
def J (i : ℕ) := (1/√(2*π)) * ∫ x : ℝ, x^i * G x

lemma ji (i : ℕ) : Integrable (fun x : ℝ => x^i * G x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
    (s := (i:ℝ)) (by linarith)
  apply h.congr
  filter_upwards with x
  rw [Real.rpow_natCast,G]
  ring_nf

lemma recurrence (i : ℕ) : J (i+1) = i * J (i-1) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x^i) (u' := fun x => i*x^(i-1))
    (v := G) (v' := fun x => -(x*G x))
    (fun x _ => by simpa using (hasDerivAt_id' x).fun_pow i)
    (fun x _ => by
      unfold G
      convert (((hasDerivAt_id' x).fun_pow 2).neg.div_const 2).exp using 1
      norm_num
      ring)
    (by simpa [Pi.mul_def, pow_succ, mul_assoc] using (ji (i+1)).neg)
    (by simpa [Pi.mul_def, mul_assoc] using (ji (i-1)).const_mul (i:ℝ))
    (ji i)
  simp only [mul_neg, ← mul_assoc, integral_neg, neg_inj, ← pow_succ] at h
  simp_rw [mul_assoc (i:ℝ), integral_const_mul] at h
  rw [J, J,h]; ring

lemma evenJ (k : ℕ) : J (2*k) * (2^k * k.factorial) = (2*k).factorial := by
  induction k with
  | zero =>
    have h : (∫ x, G x) = √(2*π) := by
      convert integral_gaussian (1/2) using 1
      · unfold G; congr 1; ext; ring
      · congr 1; ring
    simp [J,h]; field_simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, recurrence, Nat.add_sub_cancel,
      Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k), Nat.factorial_succ k, pow_succ]
    push_cast
    rw [← ih]
    ring

lemma oddJ (k : ℕ) : J (2*k+1) = 0 := by
  induction k with
  | zero => rw [recurrence]; norm_num
  | succ k ih => rw [recurrence, show 2*(k+1)-1 = 2*k+1 by omega, ih,mul_zero]

open Equiv Equiv.Perm
def invs (n : ℕ) := (Finset.univ : Finset (Perm (Fin n))).filter fun p => p^2 = 1

lemma pairs (n k : ℕ) :
    ((invs n).filter fun p => p.supportFinset.card = 2*k) =
      (Finset.univ.filter fun p : Perm (Fin n) => p.cycleType = Multiset.replicate k 2) := by
  ext p
  simp only [invs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp,hk⟩
    have H : p.cycleType = Multiset.replicate p.cycleType.card 2 := by
      apply Multiset.eq_replicate_card.mpr
      intro i hi
      exact le_antisymm (Nat.le_of_dvd zero_lt_two
        ((dvd_of_mem_cycleType hi).trans (orderOf_dvd_of_pow_eq_one hp))) (two_le_of_mem_cycleType hi)
    have h := p.sum_cycleType
    rw [H,Multiset.sum_replicate,smul_eq_mul,hk] at h
    exact H.trans (by congr 1; omega)
  · intro h
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, ← sum_cycleType, h,
      Multiset.sum_replicate,smul_eq_mul,Multiset.lcm_dvd]
    constructor
    · intro i hi
      have := (Multiset.mem_replicate.mp hi).2
      simp [this]
    · omega

lemma count (n k : ℕ) (hk : 2*k ≤ n) :
    (((invs n).filter fun p => p.supportFinset.card = 2*k).card : ℝ) =
      J (2*k) * n.choose (2*k) := by
  rw [pairs]
  have h := card_of_cycleType_mul_eq (Fin n) (Multiset.replicate k 2)
  have hp : (∏ i ∈ (Multiset.replicate k 2).toFinset,
      (Multiset.count i (Multiset.replicate k 2)).factorial) = k.factorial := by
    rw [Multiset.toFinset_replicate]
    split_ifs with h
    · simp [h]
    · simp
  rw [hp, Multiset.sum_replicate,smul_eq_mul, mul_comm k 2,
    Fintype.card_fin, Multiset.prod_replicate, ite_eq_left ⟨hk,by
      intro i hi; exact ((Multiset.mem_replicate.mp hi).2).ge⟩] at h
  have he := Nat.choose_mul_factorial_mul_factorial hk
  apply mul_right_cancel₀ (show ((↑(n-2*k).factorial:ℝ) * 2^k * k.factorial) ≠ 0 by positivity)
  have H := congrArg (fun m : ℕ => (m:ℝ)) (h.trans he.symm)
  push_cast at H
  rw [H, ← evenJ]
  ring

/-- ana.asymptotics.involutions.proof, step 1, pair counts and Gaussian moments. -/
theorem formula (n : ℕ) : ((invs n).card : ℝ) =
    (1/√(2*π)) * ∫ x : ℝ, (1+x)^n * exp (-x^2/2) := by
  have maps : MapsTo (fun p : Perm (Fin n) => p.supportFinset.card) (invs n) (Finset.range (n+1)) :=
    fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using p.supportFinset.card_le_univ))
  rw [Finset.card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  let T (i : ℕ) (x : ℝ) := x^i * G x * n.choose i
  have he : (fun x : ℝ => (1+x)^n * exp (-x^2/2)) =
      fun x => ∑ i ∈ Finset.range (n+1), T i x := by
    ext1 x
    rw [add_comm, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [T,G,one_pow]
    ring
  rw [he, integral_finsetSum _ (fun i _ => (ji i).mul_const (↑(n.choose i):ℝ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_mul_const, ← mul_assoc]
  change _ = J i * _
  obtain ⟨k,rfl⟩ | ⟨k,rfl⟩ := Nat.even_or_odd i
  · rw [← two_mul] at *
    exact count n k (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · rw [oddJ,zero_mul]
    have empty : ((invs n).filter fun p => p.supportFinset.card = 2*k+1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨h,hk⟩ := Finset.mem_filter.mp hp
      have := two_dvd_card_supportFinset (Finset.mem_filter.mp h).2
      omega
    simp [empty]

/-- ana.asymptotics.involutions.proof, exact identity and equivalent. -/
theorem involutions :
    (∀ n, ((invs n).card : ℝ) = (1/√(2*π)) * ∫ x : ℝ, (1+x)^n * exp (-x^2/2)) ∧
    Tendsto (fun n : ℕ => ((invs n).card : ℝ) /
      ((1/√2) * ((n:ℝ)/exp 1)^((n:ℝ)/2) * exp (√n-1/4))) atTop (𝓝 1) := by
  refine ⟨formula,integralRatio.congr fun n => ?_⟩
  rw [formula]
end
end Arche.Lessons.Asymptotics.Involutions
