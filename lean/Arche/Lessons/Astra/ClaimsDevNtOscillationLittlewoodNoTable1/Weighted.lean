import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Weighted
open Filter MeasureTheory Real Set
open scoped Topology Interval

def err (x : ℝ) := Chebyshev.theta x - x
def area (x : ℝ) := ∫ t in (2:ℝ)..x, err t

lemma translate (h : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |∫ t in (2:ℝ)..x, (Chebyshev.psi t - t)| ≤ C * x * √x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → |area x| ≤ C * x * √x := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C+|D|,by positivity,fun x hx => ?_⟩
  have xp : 0 < x := by linarith
  have eq : area x = (∫ t in (2:ℝ)..x, Chebyshev.psi t - t) -
      ∫ t in (2:ℝ)..x, Chebyshev.psi t - Chebyshev.theta t := by
    rw [←intervalIntegral.integral_sub (f:=fun t => Chebyshev.psi t - t) (Chebyshev.psi_mono.intervalIntegrable.sub
      (continuous_id.intervalIntegrable ..))
      (Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable)]
    unfold area err
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have b : |∫ t in (2:ℝ)..x, Chebyshev.psi t - Chebyshev.theta t| ≤ |D| * √x*|x-2| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hx] at ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))]
    exact (hD t).trans (mul_le_mul (le_abs_self D) (sqrt_le_sqrt ht.2)
      (sqrt_nonneg _) (abs_nonneg _))
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at b
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add (h x hx) b).trans (by nlinarith [show 0 ≤ |D| * √x by positivity]))

def w (x : ℝ) := (x * log x ^ 2)⁻¹
def slope (x : ℝ) := -(log x+2)/(x^2*log x ^ 3)
def G (C x : ℝ) := 12*C*√x / log x ^ 2
def rate (C x : ℝ) := C*(6*log x-24)/(√x * log x^3)

lemma dw {x : ℝ} (hx : 1 < x) : HasDerivAt w (slope x) x := by
  have p : 0 < x := by linarith
  have l := log_pos hx
  convert ((hasDerivAt_id' x).mul ((hasDerivAt_log p.ne').pow 2)).inv
    (by change x * log x ^ 2 ≠ 0; positivity) using 1
  · rfl
  unfold slope
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

lemma dG (C : ℝ) {x : ℝ} (hx : 1 < x) : HasDerivAt (G C) (rate C x) x := by
  have p : 0 < x := by linarith
  have l := log_pos hx
  have s := sqrt_pos_of_pos p
  convert ((hasDerivAt_sqrt p.ne').const_mul (12*C)).div
    ((hasDerivAt_log p.ne').pow 2) (by change log x ^ 2 ≠ 0; positivity) using 1
  · rfl
  unfold rate
  simp only [Pi.pow_apply]
  field_simp
  ring_nf
  simp [sq_sqrt p.le]

lemma comparison {C x : ℝ} (hC : 0 < C) (hp : 1 < x) (hl : 8 ≤ log x)
    (hb : |area x| ≤ C*x*√x) : ‖slope x * area x‖ ≤ rate C x := by
  have p : 0 < x := by linarith
  have l := log_pos hp
  have s := sqrt_pos_of_pos p
  rw [Real.norm_eq_abs,abs_mul,slope,abs_div,abs_neg,abs_of_pos (by positivity : 0 < log x+2),
    abs_of_pos (by positivity : 0 < x^2 * log x^3)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  unfold rate
  field_simp
  nlinarith [sq_sqrt p.le, mul_le_mul_of_nonneg_left hl p.le]

def I (x : ℝ) := ∫ t in (2:ℝ)..x, err t / (t * log t ^ 2)
def J (x : ℝ) := slope x * area x

lemma loc : LocallyIntegrable err volume :=
  Chebyshev.theta_mono.locallyIntegrable.sub continuous_id.locallyIntegrable

lemma ac {x : ℝ} (hx : 2 ≤ x) : AbsolutelyContinuousOnInterval area 2 x :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    (loc.integrableOn_isCompact isCompact_Icc)).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)

lemma contJ {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) : IntervalIntegrable J volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul _ ((ac (ha.trans hb)).continuousOn.mono (by
    rw [uIcc_of_le hb,uIcc_of_le (ha.trans hb)]
    exact Icc_subset_Icc_left ha))
  intro t ht
  rw [uIcc_of_le hb] at ht
  have ht' : 1 < t := by linarith [ht.1]
  have hp : 0 < t := by linarith
  have l := log_pos ht'
  unfold slope
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch:=positivity)

lemma parts {x : ℝ} (hx : 2 ≤ x) : I x = w x * area x - ∫ t in (2:ℝ)..x, J t := by
  have hw : AbsolutelyContinuousOnInterval w 2 x := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro t ht
    rw [uIcc_of_le hx] at ht
    have hp : 0 < t := by linarith [ht.1]
    have l := log_pos (show 1 < t by linarith [ht.1])
    unfold w
    apply ContDiffAt.contDiffWithinAt
    fun_prop (disch:=positivity)
  have e : area 2 = 0 := by simp [area]
  calc
    _ = ∫ t in (2:ℝ)..x, w t * deriv area t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral loc] with t h _
      have da : deriv area t = err t := (h 2).deriv
      change err t / _ = w t * deriv area t
      rw [da,w,div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [hw.integral_mul_deriv_eq_deriv_mul (ac hx),e,mul_zero,sub_zero]
      congr 1
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hx] at ht
      change deriv w t * area t = _
      rw [(dw (show 1 < t by linarith [ht.1])).deriv]
      rfl

lemma estimate {C A x : ℝ} (hC : 0 < C)
    (hb : ∀ x, 2 ≤ x → |area x| ≤ C*x*√x)
    (ha : 2 ≤ A) (hl : 8 ≤ log A) (hx : A ≤ x) :
    |I x| ≤ |∫ t in (2:ℝ)..A, J t| + 13*C*√x / log x ^ 2 := by
  have hp : 0 < A := by linarith
  have xp : 0 < x := by linarith
  have lx := log_pos (show 1 < x by linarith)
  have ci : IntervalIntegrable (rate C) volume A x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx] at ht
    have tp : 0 < t := by linarith [ht.1]
    have l := log_pos (show 1 < t by linarith [ht.1])
    have s := sqrt_pos_of_pos tp
    unfold rate
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch:=positivity)
  have tail : |∫ t in A..x, J t| ≤ G C x := by
    rw [←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le (g:=rate C) hx _ ci).trans
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G C) _ ci]
      · exact sub_le_self _ (by unfold G;positivity)
      intro t ht
      rw [uIcc_of_le hx] at ht
      exact dG _ (by linarith [ht.1])
    · exact Eventually.of_forall fun t ht => comparison hC (by linarith [ht.1])
        (hl.trans (Real.log_le_log hp ht.1.le)) (hb _ (ha.trans ht.1.le))
  have top : |w x * area x| ≤ C*√x / log x ^ 2 := by
    rw [abs_mul,w,abs_of_pos (by positivity : 0 < (x * log x ^ 2)⁻¹)]
    apply (mul_le_mul_of_nonneg_left (hb x (ha.trans hx)) (by positivity)).trans
    field_simp
    exact le_rfl
  rw [parts (ha.trans hx),←intervalIntegral.integral_add_adjacent_intervals
    (contJ le_rfl ha) (contJ ha hx)]
  apply (abs_sub _ _).trans
  apply (add_le_add top ((abs_add_le _ _).trans (add_le_add le_rfl tail))).trans
  unfold G
  exact le_of_eq (by ring)

theorem weighted (h : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    |∫ t in (2:ℝ)..x, (Chebyshev.psi t - t)| ≤ C * x * Real.sqrt x) :
    Tendsto (fun x : ℝ => (∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) /
      (t * Real.log t ^ 2)) * Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := translate h
  obtain ⟨A,ha,hl⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 8))).exists
  let K := |∫ t in (2:ℝ)..A, J t|
  have small : Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
    simp only [sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).tendsto_div_nhds_zero
  have upper : Tendsto (fun x : ℝ => K * (log x / √x) + (13*C) * (log x)⁻¹)
      atTop (𝓝 0) := by
    simpa using (small.const_mul K).add
      (Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (13*C))
  change Tendsto (fun x : ℝ => I x * log x / √x) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop A] with x hx
  have p : 0 < x := by linarith
  have l := log_pos (show 1 < x by linarith)
  have s := sqrt_pos_of_pos p
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos l,abs_of_pos s]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (estimate hC hb ha hl hx) l.le) s.le).trans
  unfold K
  exact le_of_eq (by field_simp)

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable1.Weighted
