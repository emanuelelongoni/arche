import Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Gaussian

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Mixture
open Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Gaussian
open MeasureTheory Set Filter
open scoped FourierTransform RealInnerProductSpace
noncomputable section

def bell (t : ℝ) (x : E) := g t x - (t : ℂ)⁻¹ ^ 4 * g t⁻¹ x
def mix (h : ℝ → ℂ) (x : E) := ∫ t in Ici (1:ℝ), h t * bell t x

def phase (y x : E) := Complex.exp ((↑(-2 * Real.pi * ⟪x, y⟫) * Complex.I))

lemma pnorm (y x : E) : ‖phase y x‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma gnorm (t : ℝ) (x : E) : ‖g t x‖ = Real.exp (-Real.pi * t * ‖x‖^2) := by
  rw [g, Complex.norm_exp, Complex.ofReal_re]

lemma gmono {s t : ℝ} (hst : s ≤ t) (x : E) : ‖g t x‖ ≤ ‖g s x‖ := by
  rw [gnorm, gnorm, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)

lemma bellBound {t R : ℝ} (ht : t ∈ Icc 1 R) (x : E) :
    ‖bell t x‖ ≤ 2 * ‖g R⁻¹ x‖ := by
  have ht1 := ht.1
  have htR := ht.2
  have ht0 : 0 < t := by linarith
  have h₁ := gmono (show R⁻¹ ≤ t from
    (inv_le_one_of_one_le₀ (ht1.trans htR)).trans ht1) x
  have h₂ := gmono (inv_anti₀ ht0 htR) x
  unfold bell
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have h₃ := mul_le_of_le_one_left (norm_nonneg (g t⁻¹ x))
    (show t⁻¹ ^ 4 ≤ 1 from pow_le_one₀ (inv_nonneg.mpr ht0.le) (inv_le_one_of_one_le₀ ht1))
  linarith

lemma phaseInt {t : ℝ} (ht : 0 < t) (y : E) :
    Integrable fun x => phase y x * g t x := by
  refine (integrable_g ht).mono ?_ (Eventually.of_forall fun x => ?_)
  · exact (show Continuous (fun x => phase y x * g t x) by unfold phase g; fun_prop).aestronglyMeasurable
  · simp [pnorm]

lemma exchange {t : ℝ} (ht : 0 < t) (y : E) (c : ℂ) :
    (∫ x, phase y x * (c * bell t x)) = -(c * bell t y) := by
  have h (u : ℝ) (hu : 0 < u) : (∫ x, phase y x * g u x) = (u:ℂ)⁻¹ ^ 4 * g u⁻¹ y := by
    rw [← fourier_g hu, Real.fourier_eq']
    rfl
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp_rw [bell, show ∀ p a b d : ℂ, p * (c * (a - d * b)) =
    c * (p * a - d * (p * b)) from fun _ _ _ _ => by ring]
  rw [integral_const_mul, integral_sub (phaseInt ht y)
    ((phaseInt (inv_pos.mpr ht) y).const_mul _), integral_const_mul, h t ht,
    h _ (inv_pos.mpr ht), inv_inv, Complex.ofReal_inv, inv_inv]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma joint {R : ℝ} (hr : 1 ≤ R) {h : ℝ → ℂ} (hc : ContinuousOn h (Icc 1 R)) (y : E) :
    Integrable (Function.uncurry (fun t x => phase y x * (h t * bell t x)))
      ((volume.restrict (Icc 1 R)).prod volume) := by
  have hR : 0 < R := by linarith
  have hh := hc.integrableOn_compact (μ := volume) isCompact_Icc
  have maj := (hh.integrable.norm.mul_prod (integrable_g (inv_pos.mpr hR)).norm).const_mul (2:ℝ)
  apply maj.mono'
  · rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    apply ContinuousOn.aestronglyMeasurable _ (measurableSet_Icc.prod MeasurableSet.univ)
    have hfst : ContinuousOn (fun z : ℝ × E => h z.1) (Icc 1 R ×ˢ univ) :=
      hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have nz : ∀ p ∈ (Icc 1 R ×ˢ (univ : Set E)), p.1 ≠ 0 :=
      fun p hp => ne_of_gt (lt_of_lt_of_le zero_lt_one hp.1.1)
    have nzc : ∀ p ∈ (Icc 1 R ×ˢ (univ : Set E)), (p.1 : ℂ) ≠ 0 :=
      fun p hp => Complex.ofReal_ne_zero.mpr (nz p hp)
    have gg : Continuous (fun z : ℝ × E => g z.1 z.2) := by unfold g; fun_prop
    have gg' : ContinuousOn (fun z : ℝ × E => g z.1⁻¹ z.2) (Icc 1 R ×ˢ univ) :=
      gg.comp_continuousOn (f := fun z : ℝ × E => (z.1⁻¹,z.2)) ((continuous_fst.continuousOn.inv₀ nz).prodMk continuous_snd.continuousOn)
    have pp : Continuous (fun z : ℝ × E => phase y z.2) := by unfold phase; fun_prop
    exact pp.continuousOn.mul (hfst.mul (gg.continuousOn.sub
      ((((Complex.continuous_ofReal.comp continuous_fst).continuousOn.inv₀ nzc).pow 4).mul gg')))
  · rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    simp only [Function.uncurry, norm_mul, pnorm, one_mul]
    exact (mul_le_mul_of_nonneg_left (bellBound hz.1 z.2) (norm_nonneg _)).trans_eq (by ring)

lemma eigen {h : ℝ → ℂ} (hc : ContinuousOn h (Ici 1))
    (hz : ∀ᶠ t in atTop, h t = 0) : 𝓕 (mix h) = -mix h := by
  obtain ⟨R, he⟩ := eventually_atTop.1 (hz.and (eventually_ge_atTop 1))
  have hR := (he R le_rfl).2
  have cut (x : E) : mix h x = ∫ t in Icc 1 R, h t * bell t x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht
    rw [(he t (le_of_not_ge fun e => ht.2 ⟨ht.1, e⟩)).1, zero_mul]
  funext y
  rw [Real.fourier_eq', Pi.neg_apply, cut, ← integral_neg]
  simp only [smul_eq_mul, cut, ← integral_const_mul]
  change (∫ x, ∫ t in Icc 1 R, phase y x * (h t * bell t x)) = _
  rw [← integral_integral_swap (joint hR (hc.mono Icc_subset_Ici_self) y)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    exchange (lt_of_lt_of_le zero_lt_one ht.1) y _

lemma zero (h : ℝ → ℂ) : mix h 0 = ∫ t in Ici (1:ℝ), h t * (1 - (t:ℂ)⁻¹ ^ 4) := by
  simp [mix, bell, g]

def ramp (a t : ℝ) := max 0 (a - t)
def weight (t : ℝ) := 1 - t⁻¹ ^ 4

lemma witness : ∃ h : ℝ → ℝ, ContinuousOn h (Ici 1) ∧ (∀ᶠ t in atTop, h t = 0) ∧
    (∃ t ∈ Ici (1:ℝ), h t ≠ 0) ∧ mix (fun t => (h t : ℂ)) 0 = 0 := by
  have calc0 (h : ℝ → ℝ) (hz : ∀ t, 3 ≤ t → h t = 0) :
      mix (fun t => (h t : ℂ)) 0 = ↑(∫ t in Icc (1:ℝ) 3, h t * weight t) :=
      by
        rw [zero, ← integral_complex_ofReal, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          measurableSet_Ici (show Icc (1:ℝ) 3 ⊆ Ici 1 from Icc_subset_Ici_self)]
        · simp [weight]
        · intro t ht
          rw [hz t (le_of_not_ge fun e => ht.2 ⟨ht.1, e⟩)]
          simp
  let a := ∫ t in Icc (1:ℝ) 3, ramp 2 t * weight t
  let b := ∫ t in Icc (1:ℝ) 3, ramp 3 t * weight t
  have vanish (t : ℝ) (ht : 3 ≤ t) : ramp 2 t = 0 ∧ ramp 3 t = 0 :=
    ⟨max_eq_left (by linarith), max_eq_left (by linarith)⟩
  by_cases ha : a = 0
  · refine ⟨ramp 2, by unfold ramp; fun_prop, ?_, ⟨1, by simp, by norm_num [ramp]⟩, ?_⟩
    · exact (eventually_ge_atTop 3).mono fun t ht => (vanish t ht).1
    · rw [calc0 _ (fun t ht => (vanish t ht).1), show (∫ t in Icc (1:ℝ) 3, ramp 2 t * weight t) = 0 from ha]
      simp
  let h := fun t => b * ramp 2 t - a * ramp 3 t
  have hz (t : ℝ) (ht : 3 ≤ t) : h t = 0 := by simp [h, (vanish t ht).1, (vanish t ht).2]
  refine ⟨h, by unfold h ramp; fun_prop, (eventually_ge_atTop 3).mono hz,
    ⟨2, by norm_num, by norm_num [h, ramp, ha]⟩, ?_⟩
  have hi (c : ℝ) : IntegrableOn (fun t => ramp c t * weight t) (Icc 1 3) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    have hn : ∀ t ∈ Icc (1:ℝ) 3, t ≠ 0 := fun t ht => ne_of_gt (zero_lt_one.trans_le ht.1)
    exact (show Continuous (ramp c) by unfold ramp; fun_prop).continuousOn.mul
      (continuousOn_const.sub ((continuousOn_id.inv₀ hn).pow 4))
  rw [calc0 h hz]
  simp only [h, sub_mul, mul_assoc]
  rw [integral_sub ((hi 2).integrable.const_mul b) ((hi 3).integrable.const_mul a),
    integral_const_mul, integral_const_mul]
  change ((b*a-a*b : ℝ) : ℂ) = 0
  rw [mul_comm b, sub_self, Complex.ofReal_zero]

theorem m5 :
    (∀ h : ℝ → ℂ, ContinuousOn h (Ici 1) → (∀ᶠ t in atTop, h t = 0) →
      𝓕 (mix h) = -mix h ∧ mix h 0 = ∫ t in Ici (1:ℝ), h t * (1 - (t:ℂ)⁻¹ ^ 4)) ∧
    ∃ h : ℝ → ℝ, ContinuousOn h (Ici 1) ∧ (∀ᶠ t in atTop, h t = 0) ∧
      (∃ t ∈ Ici (1:ℝ), h t ≠ 0) ∧ mix (fun t => (h t : ℂ)) 0 = 0 :=
  ⟨fun h hc hz => ⟨eigen hc hz, zero h⟩, witness⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Mixture

