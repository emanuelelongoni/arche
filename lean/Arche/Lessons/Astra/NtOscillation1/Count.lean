import Arche.Lessons.Astra.NtOscillation1.Shared
import Arche.Lessons.Astra.NtExplicit1.Principal

namespace Arche.Lessons.Astra.NtOscillation1.Count
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Link Landau
open Arche.Lessons.Astra.NtExplicit1

/-- The extension is zero below log 2, where the normalising integral
in the question has not yet started. -/
def smoothPart (u : ℝ) := li (max 2 (Real.exp u))
def raw (u : ℝ) := primes (Real.exp u) - smoothPart u
def b := tilt raw
def k := moment b

theorem li_eq {x : ℝ} (hx : 2 ≤ x) : li x = Principal.li x - Principal.li 2 := by
  have hi : ContinuousOn (fun t => 1 / Real.log t) (Icc 2 x) := by
    intro t ht
    have h : 1 < t := by linarith [ht.1]
    have hn := (Real.log_pos h).ne'
    have h0 := (zero_lt_one.trans h).ne'
    fun_prop (disch := assumption)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hi.integrableOn_Icc)
  rw [uIcc_of_le hx]
  intro t ht
  exact Principal.deriv_li (by linarith [ht.1]) (by linarith [ht.1])

theorem cont : Continuous smoothPart := by
  have h : Continuous (fun t : ℝ => max 2 (Real.exp t)) := by fun_prop
  have he : smoothPart = fun t => Principal.li (max 2 (Real.exp t)) - Principal.li 2 :=
    funext fun _ => li_eq (le_max_left _ _)
  rw [he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h1 := le_max_left (2:ℝ) (Real.exp t)
  exact ((Principal.deriv_li (x := max 2 (Real.exp t)) (by linarith)
    (by linarith)).continuousAt.comp (f := fun t => max 2 (Real.exp t)) (x := t) h.continuousAt).sub continuousAt_const

lemma mono : Monotone (fun u => primes (Real.exp u)) := by
  intro u v huv
  exact Nat.cast_le.mpr <| Nat.monotone_primeCounting (Nat.floor_mono (Real.exp_le_exp.mpr huv))

lemma meas_raw : Measurable raw := mono.measurable.sub cont.measurable
lemma meas_b : Measurable b := meas_raw.mul (by fun_prop)
lemma meas_k : Measurable k := measurable_id.mul meas_b

lemma small {u : ℝ} (h : Real.exp u < 2) : raw u = 0 := by
  have hf : ⌊Real.exp u⌋₊ < 2 := (Nat.floor_lt (Real.exp_pos u).le).mpr (by simpa using h)
  simp [raw, smoothPart, max_eq_left h.le, li, primes,
    Nat.primeCounting_eq_zero_iff.mpr (show ⌊Real.exp u⌋₊ ≤ 1 by omega)]

lemma size (u : ℝ) (_hu : 0 ≤ u) : |raw u| ≤ 4 * Real.exp u := by
  rcases lt_or_ge (Real.exp u) 2 with he | he
  · rw [small he, abs_zero]; positivity
  have hp : |primes (Real.exp u)| ≤ Real.exp u + 1 := by
    rw [primes, abs_of_nonneg (by positivity), Nat.primeCounting_eq_primeCounting'_succ]
    have hn : (⌊Real.exp u⌋₊ + 1).primeCounting' ≤ ⌊Real.exp u⌋₊ + 1 := Nat.count_le _
    have := Nat.floor_le (Real.exp_pos u).le
    exact (Nat.cast_le.mpr hn).trans (by push_cast; linarith)
  have hl : |smoothPart u| ≤ 2 * |Real.exp u - 2| := by
    rw [smoothPart, max_eq_right he, li, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    rw [uIoc_of_le he]
    intro t ht
    have ht' : 1 / 2 < Real.log t :=
      (show 1 / 2 < Real.log 2 by linarith [Real.log_two_gt_d9]).trans_le
        (Real.log_le_log (by norm_num) ht.1.le)
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (by linarith : 0 < Real.log t))]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hl
  exact (abs_sub _ _).trans (by linarith)

lemma bsize (u : ℝ) (hu : 0 ≤ u) : |b u| ≤ 4 * Real.exp (1/2 * u) := by
  rw [b, tilt, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (size u hu) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

lemma init {z : ℂ} (hz : 1/2 < z.re) : Conv b z := expBound meas_b bsize hz

lemma bounded (K c A : ℝ) : ∃ B, ∀ u ∈ Icc 0 A, |K + c * k u| ≤ B := by
  refine ⟨|K| + |c| * (A * (4 * Real.exp (1/2 * A))), fun u hu => ?_⟩
  have h := hu.1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, k, moment, abs_mul, abs_of_nonneg h]
  have hi := bsize u h
  have hj := hu.2
  have hA := h.trans hj
  have hz : |b u| ≤ 4 * Real.exp (1/2 * A) := hi.trans (by gcongr)
  gcongr

lemma eq_scaled {u : ℝ} (h : 2 ≤ Real.exp u) : k u = scaled (Real.exp u) := by
  rw [k, moment, b, tilt, raw, smoothPart, max_eq_right h, scaled, Real.log_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, neg_mul,
    Real.exp_neg, mul_comm (1/2:ℝ) u, div_eq_mul_inv]
  ring

lemma obtain_b {z : ℂ} (h : Conv k z) : Conv b z := by
  refine (h.norm.const_mul 2).mono' (by unfold kernel; exact
    (Complex.measurable_ofReal.comp meas_b).aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [nker, nker, k, moment, abs_mul, abs_of_nonneg (show 0 ≤ u from hu)]
  rcases lt_or_ge (Real.exp u) 2 with hx | hx
  · simp [b, tilt, small hx]
  have ha := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr hx
  have he : 1 ≤ 2 * u := by linarith [Real.log_two_gt_d9]
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) he) (Real.exp_pos _).le
private lemma before {u : ℝ} (hu : 0 ≤ u) (h : u ≤ Real.log 2) :
    (∫ t in (0:ℝ)..u, raw t) = 0 := by
  rw [intervalIntegral.integral_of_le hu, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  exact small ((Real.exp_lt_exp.mpr (ht.2.trans_le h)).trans_eq (Real.exp_log (by norm_num)))

private lemma smooth_integral {u : ℝ} (h : Real.log 2 ≤ u) :
    (∫ t in Real.log 2..u, smoothPart t) = u * smoothPart u - Real.exp u + 2 := by
  let f (t : ℝ) := t * (Principal.li (Real.exp t) - Principal.li 2) - Real.exp t
  have E (t : ℝ) (ht : Real.log 2 ≤ t) :
      smoothPart t = Principal.li (Real.exp t) - Principal.li 2 := by
    have e := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp ht
    rw [smoothPart, max_eq_right e, li_eq e]
  have d (t) (ht : t ∈ uIcc (Real.log 2) u) : HasDerivAt f (smoothPart t) t := by
    rw [uIcc_of_le h] at ht
    have h0 : 0 < t := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le ht.1
    have hd := (Principal.deriv_li (Real.exp_pos t) (Real.one_lt_exp_iff.mpr h0).ne').comp t
      (Real.hasDerivAt_exp t)
    convert ((hasDerivAt_id' t).mul (hd.sub_const (Principal.li 2))).sub
      (Real.hasDerivAt_exp t) using 1
    · rfl
    simp only [Function.comp_apply, Real.log_exp, E t ht.1]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cont.intervalIntegrable _ _), E u h]
  simp [f, Real.exp_log (by norm_num : (0:ℝ)<2)]

private lemma prime_integral (u : ℝ) :
    (∫ t in Real.log 2..u, primes (Real.exp t)) =
      ∫ x in (2:ℝ)..Real.exp u, primes x / x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.log 2) (b := u) (g := fun x => primes x / x)
    Real.continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t)
      (fun t _ => (Real.exp_pos t).le)
  simpa [Function.comp_def, (Real.exp_pos _).ne', Real.exp_log (by norm_num : (0:ℝ) < 2)] using h

/-- Abel summation in logarithmic coordinates, with the correction for
the normalisation li(2) = 0 shown explicitly. -/
theorem abel {u : ℝ} (hu : 0 ≤ u) :
    u * raw u - (∫ t in (0:ℝ)..u, raw t) =
      Chebyshev.theta (Real.exp u) - Real.exp u + min (Real.exp u) 2 := by
  rcases lt_or_ge (Real.exp u) 2 with he | he
  · have hl := le_of_lt ((Real.exp_lt_exp.mp
      (he.trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 2)).symm)))
    rw [small he, before hu hl, Chebyshev.theta_eq_zero_of_lt_two he, min_eq_left he.le]
    ring
  have h := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr he
  have hi (a b : ℝ) : IntervalIntegrable raw volume a b :=
    mono.intervalIntegrable.sub (cont.intervalIntegrable a b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.log 2)) (hi _ u),
    before (Real.log_nonneg (by norm_num)) le_rfl, zero_add, min_eq_right he,
    Chebyshev.theta_eq_primeCounting_mul_log_sub_integral he, Real.log_exp]
  unfold raw
  rw [intervalIntegral.integral_sub mono.intervalIntegrable (cont.intervalIntegrable _ _),
    smooth_integral h, prime_integral]
  unfold primes
  ring

end
end Arche.Lessons.Astra.NtOscillation1.Count
