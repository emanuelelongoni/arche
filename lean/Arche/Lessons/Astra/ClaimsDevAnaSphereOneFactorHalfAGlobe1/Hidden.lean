import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Caps

/-! The primitive has mean zero at order at least two. Reflect an interior zero into the upper half. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Hidden

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre


lemma derivative_G (l : ℕ) (c : ℝ) : HasDerivAt (G l) (- (P l).eval c) c :=
  intervalIntegral.integral_hasDerivAt_left ((P l).continuous.intervalIntegrable _ _)
    ((P l).continuous.stronglyMeasurableAtFilter _ _) (P l).continuous.continuousAt

lemma cont (l : ℕ) : Continuous (G l) := continuous_iff_continuousAt.mpr fun t =>
  (derivative_G l t).continuousAt

lemma ends {l : ℕ} (hl : 1 ≤ l) : G l (-1) = 0 ∧ G l 1 = 0 := by
  have he := lower l 1 (by rw [degree_one]; exact_mod_cast (show 0 < l by omega))
  simp [G, show (∫ x in (-1:ℝ)..1, (P l).eval x) = 0 by simpa using he]

lemma mean_zero {l : ℕ} (hl : 2 ≤ l) : (∫ t in (-1:ℝ)..1, G l t) = 0 := by
  have he : (∫ t in (-1:ℝ)..1, (1+t)*(P l).eval t) = 0 := by
    have d : (1 + X : ℝ[X]).degree < l := by
      refine (degree_add_le _ _).trans_lt ?_
      rw [degree_one, degree_X]
      rw [max_eq_right zero_le_one]
      exact_mod_cast (show 1 < l by omega)
    simpa using lower l _ d
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (u := fun t => 1+t) (v := G l)
    (u' := fun _ => 1) (v' := fun t => -(P l).eval t)
    (by fun_prop) (cont l).continuousOn
    (fun t _ => (hasDerivAt_id' t).const_add 1) (fun t _ => derivative_G l t)
    intervalIntegrable_const ((P l).continuous.neg.intervalIntegrable _ _)
  have hz := ends (show 1 ≤ l by omega)
  simp only [mul_neg, intervalIntegral.integral_neg, he, hz.1, hz.2, mul_zero, one_mul] at h
  linarith

lemma zero {l : ℕ} (hl : 2 ≤ l) : ∃ c ∈ Ioo (-1 : ℝ) 1, G l c = 0 := by
  have hu : IntegrableOn (G l) (Ioo (-1) 1) := (cont l).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi : (∫ t in Ioo (-1:ℝ) 1, G l t) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact mean_zero hl
  obtain ⟨c,hc,he⟩ := exists_eq_setAverage (isConnected_Ioo (by norm_num : (-1:ℝ) < 1))
    (cont l).continuousOn hu (measure_Ioo_lt_top.ne) (by rw [Real.volume_Ioo]; norm_num)
  exact ⟨c,hc,by simpa only [setAverage_eq, hi, smul_zero] using he⟩

lemma neg {l : ℕ} (hl : 2 ≤ l) (c : ℝ) (hz : G l c = 0) : G l (-c) = 0 := by
  have hp : 1 ≤ l := by omega
  rw [Primitive.formula hp, div_eq_zero_iff] at hz
  have he := hz.resolve_right (by positivity)
  have pa (j : ℕ) : (P j).eval (-c) = (-1:ℝ)^j * (P j).eval c := by
    simpa [eval_comp] using congrArg (eval c) (parity j)
  rw [Primitive.formula hp, Primitive.diff, eval_sub, pa, pa,
    show (-1:ℝ) ^ (l+1) = (-1:ℝ)^(l-1) by
      rw [show l+1=l-1+2 by omega, pow_add]; norm_num, ← mul_sub, ← eval_sub]
  rw [show P (l-1) - P (l+1) = Primitive.diff l from rfl, he, mul_zero, zero_div]

theorem certificate (l : ℕ) (hl : 2 ≤ l) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ (∫ t in c..1, (P l).eval t) = 0 ∧
      (∀ a, 0 < σ.real (cap a c) ∧ σ.real (cap a c) ≤ σ.real univ / 2) ∧
      (∀ p : S → ℂ, Pattern l p → ∀ a, avg c p a = 0) := by
  obtain ⟨c,hc,hz⟩ := zero hl
  obtain ⟨d,hd,hd',he⟩ : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ G l d = 0 := by
    rcases le_total 0 c with h|h
    · exact ⟨c,h,hc.2,hz⟩
    · exact ⟨-c,neg_nonneg.mpr h,by linarith [hc.1],neg hl c hz⟩
  have hm : -1 < d := by linarith
  refine ⟨d,hd,hd',he,fun a => ⟨Surface.area_pos a hm.le hd',?_⟩,fun p hp a => ?_⟩
  · have u : cap a (-1) = univ := eq_univ_of_forall fun x => (height_mem a x).1
    rw [Surface.area a hm.le hd'.le, ← u, Surface.area a le_rfl (by norm_num)]
    nlinarith [Real.pi_pos]
  · rw [(Caps.certificate l hm hd' p hp).1 a]
    simp [Shared.factor, he]

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Hidden
