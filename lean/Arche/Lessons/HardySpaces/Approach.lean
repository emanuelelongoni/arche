import Arche.Lessons.HardySpaces.Radial

/-! # Poisson integrals of functions in `L^p`: step 3 of `ana.hardy.poisson.proof` -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal Real

namespace Arche.Lessons.HardySpaces.Approach
noncomputable section
open Series Kernel Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

/-! ### Step 3 -/

lemma joint (hr : r ∈ Ico (0 : ℝ) 1) : Continuous fun x : Circle × Circle => P (r * x.1) x.2 := by
  have a : Continuous fun x : Circle × Circle => 1 - ‖(r : ℂ) * x.1‖ ^ 2 := by fun_prop
  have b : Continuous fun x : Circle × Circle => ‖(x.2 : ℂ) - r * x.1‖ ^ 2 := by fun_prop
  exact a.div b fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne (rcirc hr x.1) x.2))

lemma P_bdd (hr : r ∈ Ico (0 : ℝ) 1) : ∃ c, ∀ ζ ξ : Circle, ‖P (r * ζ) ξ‖ ≤ c := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (joint hr).continuousOn
  exact ⟨c, fun ζ ξ => hc (ζ, ξ) (mem_univ _)⟩

lemma cont_PI {g : Circle → E} (hg : Integrable g m) (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (dil (PI g) r) := by
  obtain ⟨c, hc⟩ := P_bdd hr
  refine continuous_of_dominated (bound := fun ξ => c * ‖g ξ‖)
    (fun ζ => (smul_int hg (rcirc hr ζ)).aestronglyMeasurable) (fun ζ => ae_of_all _ fun ξ => ?_)
    (hg.norm.const_mul c) (ae_of_all _ fun ξ => ?_)
  · rw [norm_smul]; gcongr; exact hc ζ ξ
  · exact ((joint hr).comp (by fun_prop : Continuous fun ζ : Circle => (ζ, ξ))).smul continuous_const

lemma lint_P {z : ℂ} (hz : z ∈ D) : ∫⁻ ζ, ENNReal.ofReal (P z ζ) ∂m = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (cont_int (cont_P hz))
    (ae_of_all _ fun ζ => (P_pos hz ζ).le), Kernel.total hz, ENNReal.ofReal_one]

/-- `|u(z)| ≤ ∫ P(z, ζ) |g(ζ)| dm(ζ)`. -/
lemma enn_le (g : Circle → E) {z : ℂ} (hz : z ∈ D) :
    ‖PI g z‖ₑ ≤ ∫⁻ ζ, ENNReal.ofReal (P z ζ) * ‖g ζ‖ₑ ∂m := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun ζ => ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (P_pos hz ζ).le]

/-- The convexity of `x ↦ x^p`, for the measure `P(z, ·) dm` of total mass `1`. -/
lemma jensen {g : Circle → E} (hg : AEStronglyMeasurable g m) {p : ℝ} (hp : 1 ≤ p) {z : ℂ}
    (hz : z ∈ D) :
    ‖PI g z‖ₑ ^ p ≤ ∫⁻ ζ, ENNReal.ofReal (P z ζ) * ‖g ζ‖ₑ ^ p ∂m := by
  have p0 : 0 < p := one_pos.trans_le hp
  let w : Circle → ℝ≥0∞ := fun ζ => ENNReal.ofReal (P z ζ)
  have mw : Measurable w := (cont_P hz).measurable.ennreal_ofReal
  have : IsProbabilityMeasure (m.withDensity w) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact lint_P hz⟩
  have ac : m.withDensity w ≪ m := withDensity_absolutelyContinuous _ _
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp (m.withDensity w) (hg.mono_ac ac)
  simp only [eLpNorm', ENNReal.rpow_one, one_div, inv_one] at h
  rw [lintegral_withDensity_eq_lintegral_mul₀ mw.aemeasurable hg.eNorm,
    lintegral_withDensity_eq_lintegral_mul₀ mw.aemeasurable (hg.eNorm.pow_const p)] at h
  have h2 := ENNReal.rpow_le_rpow ((enn_le g hz).trans h) p0.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ p0.ne', ENNReal.rpow_one] at h2

lemma contraction {g : Circle → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : MemLp g p m)
    (hr : r ∈ Ico (0 : ℝ) 1) : eLpNorm (dil (PI g) r) p m ≤ eLpNorm g p m := by
  have cm := (cont_PI (hg.integrable hp) hr).aestronglyMeasurable (μ := m)
  rcases eq_or_ne p ∞ with rfl | ht
  · rw [eLpNorm_exponent_top cm, eLpNormEssSup_eq_essSup_eNorm]
    refine essSup_le_of_ae_le _ (ae_of_all _ fun ζ => ?_)
    refine (enn_le g (rcirc hr ζ)).trans ?_
    calc ∫⁻ ξ, ENNReal.ofReal (P (r * ζ) ξ) * ‖g ξ‖ₑ ∂m
        ≤ ∫⁻ ξ, ENNReal.ofReal (P (r * ζ) ξ) * eLpNorm g ∞ m ∂m := by
          refine lintegral_mono_ae ?_
          rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
          filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := m)] with ξ hξ
          gcongr
      _ = eLpNorm g ∞ m := by
          rw [lintegral_mul_const' _ _ hg.eLpNorm_ne_top, lint_P (rcirc hr ζ), one_mul]
  have p0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have q1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 ht cm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 ht hg.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ ζ, ‖dil (PI g) r ζ‖ₑ ^ p.toReal ∂m
      ≤ ∫⁻ ζ, ∫⁻ ξ, ENNReal.ofReal (P (r * ζ) ξ) * ‖g ξ‖ₑ ^ p.toReal ∂m ∂m :=
        lintegral_mono fun ζ => jensen hg.aestronglyMeasurable q1 (rcirc hr ζ)
    _ = ∫⁻ ξ, ∫⁻ ζ, ENNReal.ofReal (P (r * ζ) ξ) * ‖g ξ‖ₑ ^ p.toReal ∂m ∂m :=
        lintegral_lintegral_swap ((joint hr).measurable.ennreal_ofReal.aemeasurable.mul
          ((hg.aestronglyMeasurable.eNorm.pow_const _).comp_snd))
    _ = ∫⁻ ξ, ‖g ξ‖ₑ ^ p.toReal ∂m := by
        refine lintegral_congr fun ξ => ?_
        have e : ∀ ζ : Circle, ENNReal.ofReal (P (r * ζ) ξ) * ‖g ξ‖ₑ ^ p.toReal
            = ENNReal.ofReal (P (r * ξ) ζ) * ‖g ξ‖ₑ ^ p.toReal := fun ζ => by rw [P_symm r ζ ξ]
        rw [lintegral_congr e, lintegral_mul_const _
          (cont_P (rcirc hr ξ)).measurable.ennreal_ofReal, lint_P (rcirc hr ξ), one_mul]

/-- For a continuous function the convergence is uniform. -/
lemma uniform_lim [CompleteSpace E] (h : C(Circle, E)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ ζ, ‖dil (PI h) r ζ - h ζ‖ ≤ ε := by
  let T : ℝ → C(Circle, E) := fun t => h.comp ⟨fun ζ => ζ * Circle.exp t, by fun_prop⟩ - h
  have cT : Continuous T := by
    refine Continuous.sub ?_ continuous_const
    exact ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun x : ℝ × Circle => h (x.2 * Circle.exp x.1)
      fun_prop)
  let ω : ℝ → ℝ := fun t => ‖T t‖ + ‖T (-t)‖
  have cω : Continuous ω := by fun_prop
  have ω0 : ω 0 = 0 := by
    have : T 0 = 0 := by ext ζ; simp [T]
    simp [ω, this]
  have C := core (φ := ω) (fun t => by positivity) (cω.intervalIntegrable _ _) fun η hη => by
    obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.mp (cω.continuousAt (x := 0)) η hη
    refine ⟨min (δ / 2) π, ⟨lt_min (half_pos hδ) Real.pi_pos, min_le_right _ _⟩, fun s hs => ?_⟩
    calc ∫ t in (0 : ℝ)..s, ω t ≤ ∫ t in (0 : ℝ)..s, η := by
          refine intervalIntegral.integral_mono_on hs.1 (cω.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => ?_
          have := H (x := t) (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            linarith [ht.2.trans (hs.2.trans (min_le_left _ _))])
          rw [ω0, Real.dist_eq, sub_zero] at this
          exact (le_abs_self _).trans this.le
      _ = η * s := by simp [mul_comm]
  have C2 := C.const_mul (2 * π)⁻¹
  rw [mul_zero] at C2
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, C2.eventually (gt_mem_nhds he)] with r hr small ζ
  refine (bound (cont_int h.continuous) ζ hr).trans (le_trans ?_ small.le)
  gcongr
  refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_
    (((K_cont hr).mul cω).intervalIntegrable _ _) fun t _ => ?_
  · have := K_cont hr
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (K_pos hr t).le
    · exact (T t).norm_coe_le_norm ζ
    · exact (T (-t)).norm_coe_le_norm ζ

lemma PI_sub {g k : Circle → E} (hg : Integrable g m) (hk : Integrable k m) {z : ℂ} (hz : z ∈ D) :
    PI (g - k) z = PI g z - PI k z := by
  simp only [PI, Pi.sub_apply, smul_sub]
  exact integral_sub (smul_int hg hz) (smul_int hk hz)

/-- Convergence in `L^p`. -/
lemma Lp_lim [CompleteSpace E] {g : Circle → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    (hg : MemLp g p m) :
    Tendsto (fun r => eLpNorm (dil (PI g) r - g) p m) (𝓝[<] 1) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨δ, d0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min he (zero_lt_one' ℝ≥0∞))
  have dpos : (0 : ℝ) < δ := by exact_mod_cast d0
  have d3 : (0 : ℝ) < δ / 3 := by positivity
  have e3 : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) ≤ ε := by
    rw [← ENNReal.ofReal_add d3.le d3.le, ← ENNReal.ofReal_add (by positivity) d3.le,
      show (δ / 3 + δ / 3 + δ / 3 : ℝ) = δ by ring, ENNReal.ofReal_coe_nnreal]
    exact (hδ.trans_le (min_le_left _ _)).le
  obtain ⟨k, -, near, ck, mk⟩ := hg.exists_hasCompactSupport_eLpNorm_sub_le ht
    (ENNReal.ofReal_pos.mpr d3).ne'
  have ig := hg.integrable hp
  have ik := mk.integrable hp
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, uniform_lim ⟨k, ck⟩ d3] with r hr uni
  have c2 := (cont_PI ik hr).sub ck
  have split : dil (PI g) r - g = dil (PI (g - k)) r + (dil (PI k) r - k) + (k - g) := by
    ext ζ
    simp only [Pi.sub_apply, Pi.add_apply, dil, PI_sub ig ik (rcirc hr ζ)]
    abel
  rw [split]
  refine le_trans ?_ e3
  refine (eLpNorm_add_le hp).trans
    (add_le_add ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_)) ?_)
  · exact (contraction hp (hg.sub mk) hr).trans near
  · refine (eLpNorm_le_of_ae_bound c2.aestronglyMeasurable (ae_of_all _ uni)).trans (by simp)
  · rw [eLpNorm_sub_comm]; exact near

end
end Arche.Lessons.HardySpaces.Approach
