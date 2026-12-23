import Mathlib
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

open Filter Finset Topology
namespace Arche.Lessons.Tauberian.DirichletSeries
noncomputable section

open MeasureTheory Complex

def S (a : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, a k

lemma inc {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : Monotone (S a) := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono h))
    (fun i _ _ => ha i)

lemma summatory_bigO {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {K : ℝ} (hk : ∀ x ≥ 1, S a x ≤ K*x) :
    (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h := hk n (by exact_mod_cast hn)
  simpa [S,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _ => ha i))] using h

set_option maxHeartbeats 600000 in
/-- `F(w) = w ∫₁^∞ S(x) x^{-w-1} dx`, from `n^{-w} = w ∫_n^∞ x^{-w-1} dx`. -/
lemma representation (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {w : ℂ} (hw : 1 < w.re)
    (big : (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ)) :
    LSeries (fun n => (a n : ℂ)) w =
      w * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (a k : ℂ)) * (t : ℂ)^(-(w+1)) := by
  let F (n : ℕ) := (Set.Ici (n : ℝ)).indicator
    (fun t : ℝ => (a n : ℂ) * (t : ℂ)^(-(w+1)))
  have he : (-(w+1)).re < -1 := by simp; linarith
  have hi (n : ℕ) (hn : 0 < n) : Integrable (F n) := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_cpow_of_lt he (Nat.cast_pos.mpr hn)).const_mul _
  have hs : Summable (LSeries.term (fun n => (a n : ℂ)) w) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg big ha zero_le_one hw
  have normSum : Summable (fun k : ℕ => ∫ t, ‖F (k+1) t‖) := by
    apply ((summable_nat_add_iff 1).mpr (hs.norm.div_const w.re)).congr
    intro k
    let n := k+1
    have hn : 0 < (n : ℝ) := by unfold n; positivity
    change ‖LSeries.term (fun n => (a n : ℂ)) w n‖ / w.re = ∫ t, ‖F n t‖
    simp only [F,norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
    have eq : (∫ t in Set.Ioi (n : ℝ), ‖(a n : ℂ) * (t : ℂ)^(-(w+1))‖) =
        ∫ t in Set.Ioi (n : ℝ), ‖(a n : ℂ)‖ * t^(-(w+1)).re := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hn.trans ht)]
    rw [eq,integral_const_mul,integral_Ioi_rpow_of_lt he hn,LSeries.term,
      ite_eq_right (Nat.succ_ne_zero k),norm_div,← ofReal_natCast,
      norm_cpow_eq_rpow_re_of_pos hn,show (-(w+1)).re+1 = -w.re by simp,
      Real.rpow_neg hn.le]
    ring
  have idn (k : ℕ) : LSeries.term (fun n => (a n : ℂ)) w (k+1) =
      w * ∫ t, F (k+1) t := by
    have hn : 0 < ((k+1 : ℕ) : ℝ) := by positivity
    have wo : w ≠ 0 := ne_zero_of_re_pos (by linarith)
    unfold F
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_Ioi_cpow_of_lt he hn,show -(w+1)+1 = -w by ring,cpow_neg,
      LSeries.term,ite_eq_right (Nat.succ_ne_zero k),ofReal_natCast]
    field_simp
  have changeSum (t : ℝ) : (∑' k, F (k+1) t) = ↑(S a t) * (t : ℂ)^(-(w+1)) := by
    rw [tsum_eq_sum (s := range ⌊t⌋₊) (by
      intro k hk
      apply Set.indicator_of_notMem
      intro h
      exact hk (mem_range.mpr (Nat.le_floor h)))]
    unfold S
    rw [ofReal_sum,sum_mul]
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
    · intros; omega
    · intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      have h : ((i+1 : ℕ) : ℝ) ≤ t := (Nat.le_floor_iff' (Nat.succ_ne_zero i)).mp (mem_range.mp hi)
      exact Set.indicator_of_mem h _
  unfold LSeries
  rw [← hs.sum_add_tsum_nat_add 1,sum_range_one,LSeries.term_zero,zero_add]
  simp_rw [idn]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
    (fun k => hi (k+1) (Nat.succ_pos k)) normSum,← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [changeSum]
  by_cases h : 1 ≤ t
  · rw [Set.indicator_of_mem h,S,ofReal_sum]
  · have hz : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
    simp [Set.indicator,h,S,hz]

/-- ana.tauberian.dirichlet-series.proof, step 1. Use the integral
representation of the Dirichlet series, substitute exp and subtract A/z. -/
theorem laplace (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (K A : ℝ)
    (hk : ∀ x ≥ 1, S a x ≤ K*x) (z : ℂ) (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), (↑(S a (Real.exp t)) * exp (-↑t) - ↑A) * exp (-z*t)) =
    1/(z+1) * (LSeries (fun n => (a n : ℂ)) (z+1) - A/z - A) := by
  have zo : z ≠ 0 := by intro h; simp [h] at hz
  have hw : 1 < (z+1).re := by simp [hz]
  have wo : z+1 ≠ 0 := by intro h; norm_num [h] at hw
  have rep := representation a ha hw (summatory_bigO ha hk)
  have image : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact Real.one_lt_exp_iff.mpr ht
    · intro hx
      exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (lt_trans zero_lt_one hx)⟩
  let g (t : ℝ) := ↑(S a (Real.exp t)) * exp (-↑t) * exp (-z*t)
  have changeVar : LSeries (fun n => (a n : ℂ)) (z+1) =
      (z+1) * ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [rep, ← image, integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
      (Real.exp_monotone.monotoneOn _)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (x := (Real.exp t : ℂ)) (by exact_mod_cast (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    unfold g S
    rw [Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_exp]
    simp only [mul_assoc, ← exp_add]
    rw [mul_left_comm]
    rw [← exp_add]
    congr 2
    ring
  have hn : (-z).re < 0 := by simpa
  have hi := integrableOn_exp_mul_complex_Ioi hn 0
  have ig : IntegrableOn g (Set.Ioi 0) := by
    have meas := (inc ha).measurable
    refine (hi.const_mul (K : ℂ)).mono (by unfold g; fun_prop) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    unfold g
    simp only [norm_mul, norm_exp, neg_re, ofReal_re, norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_of_nonneg (show 0 ≤ S a (Real.exp t) from sum_nonneg fun i _ => ha i),
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
    exact (hk _ (Real.one_le_exp_iff.mpr (le_of_lt ht))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos t).le)
  simp_rw [sub_mul]
  rw [integral_sub ig (hi.const_mul (A : ℂ)), integral_const_mul,
    integral_exp_mul_complex_Ioi hn, changeVar]
  simp only [ofReal_zero,mul_zero,exp_zero]
  field_simp
  ring

def D (P : ℝ → ℝ) (A x : ℝ) := (P x - A*x)/x^2

set_option maxHeartbeats 600000 in
lemma integrableD {P : ℝ → ℝ} (h : Monotone P) (A : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable (D P A) volume a b := by
  unfold D
  simp only [div_eq_mul_inv]
  refine (h.intervalIntegrable.sub (show IntervalIntegrable (fun x => A*x) volume a b
    from Continuous.intervalIntegrable (by fun_prop) _ _)).mul_continuousOn (g := fun x => (x^2)⁻¹) ?_
  refine ContinuousOn.inv₀ (continuousOn_id.pow 2) ?_
  intro x hx
  exact pow_ne_zero 2 (lt_of_lt_of_le (lt_min ha hb) hx.1).ne'

lemma kernel (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in a..b, c/t^2) = c/a - c/b ∧
    IntervalIntegrable (fun t => c/t^2) volume a b := by
  have pos (x : ℝ) (hx : x ∈ Set.uIcc a b) := lt_of_lt_of_le (lt_min ha hb) hx.1
  have hi : IntervalIntegrable (fun t => c/t^2) volume a b :=
    (continuousOn_const.div (by fun_prop) (fun x hx => pow_ne_zero _ (pos x hx).ne')).intervalIntegrable
  refine ⟨?_,hi⟩
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt (fun x => -c/x) (c/t^2) t := by
    simpa [Pi.div_def] using (hasDerivAt_const t (-c)).div (hasDerivAt_id' t) (pos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

set_option maxHeartbeats 600000 in
/-- ana.tauberian.dirichlet-series.proof, step 3. Monotonicity
turns convergence of the improper integral into the ratio limit. -/
theorem ratio {P : ℝ → ℝ} (h : Monotone P) {A L : ℝ} (ha : 0 ≤ A)
    (hc : Tendsto (fun x => ∫ t in (1 : ℝ)..x, D P A t) atTop (𝓝 L)) :
    Tendsto (fun x => P x / x) atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min (1/2 : ℝ) (ε/(2*(A+1)))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have had : A*d ≤ ε/2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*(A+1))).mp (min_le_right (1/2 : ℝ) (ε/(2*(A+1))))
    change d * _ ≤ ε at this
    nlinarith
  let F (x : ℝ) := ∫ t in (1 : ℝ)..x, D P A t
  have hi : Tendsto (fun x => F ((1+d)*x) - F x) atTop (𝓝 0) := by
    simpa [Function.comp_def,F] using
      (hc.comp ((tendsto_const_mul_atTop_of_pos (by linarith : 0 < 1+d)).mpr tendsto_id)).sub hc
  have lo : Tendsto (fun x => F x - F ((1-d)*x)) atTop (𝓝 0) := by
    simpa [Function.comp_def,F] using
      hc.sub (hc.comp ((tendsto_const_mul_atTop_of_pos (by linarith : 0 < 1-d)).mpr tendsto_id))
  have dm : 0 < 1-d := by linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hi.eventually (gt_mem_nhds (show 0 < ε*d/(2*(1+d)) by positivity)),
    lo.eventually (lt_mem_nhds (show -(ε*d/(2*(1-d))) < 0 by exact neg_neg_of_pos (by positivity)))]
    with x hx upper lower
  have hp : 0 < (1+d)*x := by positivity
  have hm : 0 < (1-d)*x := by positivity
  unfold F at upper lower
  rw [intervalIntegral.integral_interval_sub_left (integrableD h A zero_lt_one hp)
    (integrableD h A zero_lt_one hx)] at upper
  rw [intervalIntegral.integral_interval_sub_left (integrableD h A zero_lt_one hx)
    (integrableD h A zero_lt_one hm)] at lower
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra! hbad
    have he' := (div_le_iff₀ hx).mp (show P x/x ≤ A-ε by linarith)
    obtain ⟨eq,ik⟩ := kernel (-ε/2*x) hm hx
    apply lower.not_ge
    refine (intervalIntegral.integral_mono_on (by nlinarith : (1-d)*x ≤ x)
      (integrableD h A hm hx) ik ?_).trans ?_
    · intro t ht
      apply div_le_div_of_nonneg_right _ (sq_nonneg t)
      nlinarith [h ht.2,mul_le_mul_of_nonneg_left ht.1 ha,mul_le_mul_of_nonneg_right had hx.le]
    rw [eq]
    exact le_of_eq (by field_simp; ring)
  · by_contra! hbad
    have he' := (le_div_iff₀ hx).mp (show A+ε ≤ P x/x by linarith)
    obtain ⟨eq,ik⟩ := kernel (ε/2*x) hx hp
    apply upper.not_ge
    refine le_trans ?_ (intervalIntegral.integral_mono_on (by nlinarith : x ≤ (1+d)*x)
      ik (integrableD h A hx hp) ?_)
    · rw [eq]
      exact le_of_eq (by field_simp; ring)
    intro t ht
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    nlinarith [h ht.1,mul_le_mul_of_nonneg_left ht.2 ha,mul_le_mul_of_nonneg_right had hx.le]

/-- The substitution `x = e^t` in the integral of the second step. -/
lemma substitution (P : ℝ → ℝ) (A : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ x in (1:ℝ)..Real.exp T, D P A x) =
      ∫ t in (0:ℝ)..T, (P (Real.exp t) * Real.exp (-t) - A) := by
  have image : Real.exp '' Set.Ioc 0 T = Set.Ioc 1 (Real.exp T) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.one_lt_exp_iff.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
    · intro hx
      have x0 := zero_lt_one.trans hx.1
      exact ⟨Real.log x, ⟨Real.log_pos hx.1, (Real.log_le_iff_le_exp x0).mpr hx.2⟩, Real.exp_log x0⟩
  rw [intervalIntegral.integral_of_le (Real.one_le_exp hT), intervalIntegral.integral_of_le hT,
    ← image, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  have := (Real.exp_pos t).ne'
  simp only [D, smul_eq_mul, Real.exp_neg]
  field_simp

/-- ana.tauberian.dirichlet-series.proof, step 2. The transform of the first step continues to an
open set around `Re z ≥ 0`, so Newman's theorem applies to the bounded function `f`. -/
theorem converges (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (K A : ℝ) (hk : ∀ x ≥ 1, S a x ≤ K*x)
    (U : Set ℂ) (G : ℂ → ℂ) (hU : IsOpen U) (cover : {z : ℂ | 1 ≤ z.re} ⊆ U)
    (hG : DifferentiableOn ℂ G U)
    (eqG : ∀ z : ℂ, 1 < z.re → G z = LSeries (fun n => (a n : ℂ)) z - A/(z-1)) :
    ∃ l, Tendsto (fun x => ∫ t in (1:ℝ)..x, D (S a) A t) atTop (𝓝 l) := by
  let f (t : ℝ) : ℝ := S a (Real.exp t) * Real.exp (-t) - A
  have S0 (x : ℝ) : 0 ≤ S a x := sum_nonneg fun i _ => ha i
  have meas : Measurable f := by
    have := (inc ha).measurable
    unfold f; fun_prop
  have bound (t : ℝ) (ht : 0 ≤ t) : ‖(f t : ℂ)‖ ≤ |K| + |A| := by
    rw [norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (mul_nonneg (S0 _) (Real.exp_pos _).le), Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos t)]
    exact (hk _ (Real.one_le_exp ht)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos t).le)
  let W : Set ℂ := (fun z => z+1) ⁻¹' U ∩ {z | z+1 ≠ 0}
  have hW : IsOpen W := (hU.preimage (by fun_prop)).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  let H (z : ℂ) := 1/(z+1) * (G (z+1) - A)
  have hH : DifferentiableOn ℂ H W := by
    have shift : DifferentiableOn ℂ (fun z : ℂ => z+1) W := by fun_prop
    have g : DifferentiableOn ℂ (G ∘ fun z => z+1) W := hG.comp shift fun w hw => hw.1
    have q : DifferentiableOn ℂ (fun z : ℂ => 1/(z+1)) W :=
      (differentiableOn_const _).div shift fun w hw => hw.2
    exact q.mul (g.sub_const _)
  have coverW : {z : ℂ | 0 ≤ z.re} ⊆ W := by
    intro z (hz : 0 ≤ z.re)
    refine ⟨cover (show 1 ≤ (z+1).re by simpa using hz), fun h => ?_⟩
    have := congrArg re h
    simp at this
    linarith
  have key := TauCeti.LSeries.newmanLaplace_tendsto_integral (f := fun t => (f t : ℂ)) (G := H)
    (by fun_prop) bound hW coverW hH (by
      intro z hz
      rw [integral_Ici_eq_integral_Ioi]
      have := laplace a ha K A hk z hz
      unfold H
      rw [eqG (z+1) (by simpa using hz), add_sub_cancel_right,
        ← this]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [f])
  refine ⟨(H 0).re, ?_⟩
  have lim := ((continuous_re.tendsto _).comp key).comp Real.tendsto_log_atTop
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have x0 : 0 < x := by linarith
  simp only [Function.comp_apply, intervalIntegral.integral_ofReal, ofReal_re]
  have := substitution (S a) A (Real.log_nonneg hx)
  rw [Real.exp_log x0] at this
  exact this.symm

/-- ana.tauberian.dirichlet-series.proof, the whole statement. Here `S a x = ∑_{1 ≤ n ≤ x} a n`, and
Mathlib's `LSeries a z` is `∑_{n ≥ 1} a n n^{-z}`. The value `a 0` plays no part. -/
theorem average (a : ℕ → ℝ) (ha : ∀ n ≥ 1, 0 ≤ a n) (K : ℝ) (hK : ∀ x ≥ 1, S a x ≤ K*x) :
    (∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n => (a n : ℂ)) z) ∧
    ∀ (A : ℝ), 0 ≤ A → ∀ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U → {z : ℂ | 1 ≤ z.re} ⊆ U →
      DifferentiableOn ℂ G U →
      (∀ z : ℂ, 1 < z.re → G z = LSeries (fun n => (a n : ℂ)) z - A/(z-1)) →
      Tendsto (fun x => S a x / x) atTop (𝓝 A) := by
  let a' (n : ℕ) : ℝ := if n = 0 then 0 else a n
  have ha' (n : ℕ) : 0 ≤ a' n := by
    unfold a'; split_ifs with h
    · exact le_rfl
    · exact ha n (by omega)
  have eS : S a' = S a := by
    funext x
    refine sum_congr rfl fun k hk => ?_
    have := (mem_Icc.mp hk).1
    simp [a', show k ≠ 0 by omega]
  have eq {n : ℕ} (hn : n ≠ 0) : (a' n : ℂ) = a n := by simp [a', hn]
  have hK' : ∀ x ≥ 1, S a' x ≤ K*x := by rwa [eS]
  constructor
  · intro z hz
    refine (LSeriesSummable_congr z fun {n} hn => eq hn).mp
      (LSeriesSummable_of_sum_norm_bigO_and_nonneg (summatory_bigO ha' hK') ha' zero_le_one hz)
  · intro A hA U G hU cover hG eqG
    obtain ⟨l, hl⟩ := converges a' ha' K A hK' U G hU cover hG (fun z hz => by
      rw [eqG z hz, LSeries_congr (fun {n} hn => (eq hn).symm)])
    rw [← eS]
    exact ratio (inc ha') hA hl

end
end Arche.Lessons.Tauberian.DirichletSeries
