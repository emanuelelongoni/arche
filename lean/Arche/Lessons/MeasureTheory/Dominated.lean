import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.Dominated

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {f : ℕ → X → ℂ} {F : X → ℂ} {g : X → ℝ}

private theorem prepare (hf : ∀ n, Measurable (f n)) (hF : Measurable F)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hg : Integrable g μ) (dom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x) :
    Integrable F μ ∧ (∀ n, Integrable (f n) μ) ∧
    ∀ n, ∀ᵐ x ∂μ, ‖f n x - F x‖ ≤ 2 * g x := by
  have bound : ∀ᵐ x ∂μ, ‖F x‖ ≤ g x := by
    filter_upwards [lim, ae_all_iff.mpr dom] with x hx h
    exact le_of_tendsto hx.norm (Eventually.of_forall h)
  refine ⟨hg.mono' hF.aestronglyMeasurable bound,
    fun n => hg.mono' (hf n).aestronglyMeasurable (dom n), fun n => ?_⟩
  filter_upwards [bound, dom n] with x hx hn
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hn hx)

private theorem finish (hi : ∀ n, Integrable (f n) μ) (h : Integrable F μ)
    (t : Tendsto (fun n => ∫ x, ‖f n x - F x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  rw [dist_eq_norm, ← integral_sub (hi n) h]
  exact (norm_integral_le_integral_norm _).trans_lt hn

/-- ana.measure.dominated.proof-by-fatou -/
theorem byFatou (hf : ∀ n, Measurable (f n)) (hF : Measurable F)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hg : Integrable g μ) (dom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x) :
    Integrable F μ ∧ Tendsto (fun n => ∫ x, ‖f n x - F x‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  obtain ⟨h, hi, bound⟩ := prepare hf hF lim hg dom
  let G := fun x => ENNReal.ofReal (2 * g x)
  let e := fun n x => ENNReal.ofReal ‖f n x - F x‖
  let C := ∫⁻ x, G x ∂μ
  let I := fun n => ∫⁻ x, e n x ∂μ
  have fin : C ≠ ∞ := (hg.const_mul 2).lintegral_lt_top.ne
  have em (n) : Measurable (e n) := ((hf n).sub hF).norm.ennreal_ofReal
  have le (n) : e n ≤ᵐ[μ] G := (bound n).mono fun _ hx => ENNReal.ofReal_le_ofReal hx
  have sub (n) : (∫⁻ x, G x - e n x ∂μ) = C - I n :=
    lintegral_sub' (em n).aemeasurable (ne_top_of_le_ne_top fin (lintegral_mono_ae (le n))) (le n)
  have conv : ∀ᵐ x ∂μ, liminf (fun n => G x - e n x) atTop = G x := by
    filter_upwards [lim] with x hx
    have zero : Tendsto (fun n => e n x) atTop (𝓝 0) := by
      simpa [e, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hx.sub (tendsto_const_nhds (x := F x))).norm)
    simpa using (ENNReal.Tendsto.sub (tendsto_const_nhds (x := G x))
      zero (Or.inr ENNReal.zero_ne_top)).liminf_eq
  have fat : C ≤ liminf (fun n => C - I n) atTop := by
    have aux := lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n x => G x - e n x)
      (fun n => (hg.const_mul 2).aemeasurable.ennreal_ofReal.sub (em n).aemeasurable)
    rw [lintegral_congr_ae conv] at aux
    simp_rw [sub] at aux
    exact aux
  have swap : liminf (fun n => C - I n) atTop = C - limsup I atTop := by
    simp only [liminf_eq_iSup_iInf_of_nat, iInf_ge_eq_iInf_nat_add,
      limsup_eq_iInf_iSup_of_nat', ENNReal.sub_iInf, ENNReal.sub_iSup fin]
  rw [swap] at fat
  have cap : limsup I atTop ≤ C :=
    limsup_le_of_le (h := Eventually.of_forall fun n => lintegral_mono_ae (le n))
  have vanish : limsup I atTop = 0 := by
    rw [← ENNReal.sub_sub_cancel fin cap, le_antisymm tsub_le_self fat, tsub_self]
  have zero := tendsto_of_le_liminf_of_limsup_le bot_le vanish.le
  have l1 : Tendsto (fun n => ∫ x, ‖f n x - F x‖ ∂μ) atTop (𝓝 0) := by
    have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero
    rw [ENNReal.toReal_zero] at t
    exact t.congr' (Eventually.of_forall fun n =>
      (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
        ((hi n).sub h).norm.aestronglyMeasurable).symm)
  exact ⟨h, l1, finish hi h l1⟩

-- Local proof of the small-set estimate keeps this file self-contained.
private theorem small {g : X → ℝ} (hg : Integrable g μ) (pos : 0 ≤ᵐ[μ] g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B, MeasurableSet B → μ B < ENNReal.ofReal δ →
      (∫ x in B, g x ∂μ) < ε := by
  let t := fun (n : ℕ) x => min (g x) (n : ℝ)
  have hi (n) : Integrable (t n) μ := by
    refine hg.mono' ((hg.aemeasurable.inf aemeasurable_const).aestronglyMeasurable) ?_
    filter_upwards [pos] with x hx
    change 0 ≤ g x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx (Nat.cast_nonneg n))]
    exact min_le_left _ _
  have conv := integral_tendsto_of_tendsto_of_monotone hi hg
    (Eventually.of_forall fun x i j h => min_le_min le_rfl (Nat.cast_le.mpr h))
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))).mono
        fun n hn => (min_eq_left hn).symm))
  obtain ⟨m, hm, near⟩ := ((eventually_ge_atTop 1).and
    (conv.eventually (lt_mem_nhds (show (∫ x, g x ∂μ) - ε / 2 < ∫ x, g x ∂μ by
      linarith)))).exists
  have tail : (∫ x, g x - t m x ∂μ) < ε / 2 := by
    rw [integral_sub hg (hi m)]
    linarith
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨ε / (2 * m), by positivity, fun B _ hb => ?_⟩
  have fin := hb.trans ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using fin⟩
  have size := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity), lt_div_iff₀ (by positivity)] at size
  have bounded := integral_mono (hi m).integrableOn
    (integrable_const (μ := μ.restrict B) (m : ℝ)) (fun x => min_le_right _ _)
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at bounded
  have rest := setIntegral_le_integral (s := B) (hg.sub (hi m))
    (Eventually.of_forall fun x => sub_nonneg.mpr (min_le_left _ _))
  simp only [Pi.sub_apply, integral_sub hg.integrableOn (hi m).integrableOn] at rest
  linarith


private theorem tight (hg : Integrable g μ) (pos : 0 ≤ᵐ[μ] g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ E, MeasurableSet E ∧ μ E ≠ ∞ ∧ (∫ x in Eᶜ, g x ∂μ) < ε := by
  let G := hg.aemeasurable.mk g
  have eq : g =ᵐ[μ] G := hg.aemeasurable.ae_eq_mk
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let E := fun n => {x | r n < G x}
  have meas (n) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const hg.aemeasurable.measurable_mk
  have finite (n) : μ (E n) < ∞ :=
    lt_of_le_of_lt (measure_mono (show E n ⊆ {x | r n ≤ G x} from fun x hx => (show r n < G x from hx).le))
      ((hg.congr eq).measure_ge_lt_top (by unfold r; positivity))
  have inc : Monotone E := by
    intro i j hij x hx
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hij) _)) hx
  have mono : ∀ᵐ x ∂μ, Monotone fun n => (E n).indicator g x := by
    filter_upwards [pos] with x hx i j hij
    change (E i).indicator g x ≤ (E j).indicator g x
    by_cases h : x ∈ E i
    · rw [indicator_of_mem h, indicator_of_mem (inc hij h)]
    · rw [indicator_of_notMem h]
      by_cases hj : x ∈ E j
      · rwa [indicator_of_mem hj]
      · simp [hj]
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => (E n).indicator g x) atTop (𝓝 (g x)) := by
    filter_upwards [pos, eq] with x hx ex
    change 0 ≤ g x at hx
    apply tendsto_const_nhds.congr'
    rcases hx.eq_or_lt with hz | hp
    · exact Eventually.of_forall fun n => by simp [indicator, ← hz]
    · rw [ex] at hp
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hp)] with n hn
      exact (indicator_of_mem (show x ∈ E n from hn) g).symm
  have t := integral_tendsto_of_tendsto_of_monotone
    (fun n => hg.indicator (meas n)) hg mono lim
  obtain ⟨m, hm⟩ := (t.eventually (lt_mem_nhds
    (show (∫ x, g x ∂μ) - ε < ∫ x, g x ∂μ by linarith))).exists
  rw [integral_indicator (meas m)] at hm
  exact ⟨E m, meas m, (finite m).ne, by linarith [integral_add_compl (meas m) hg]⟩

/-- ana.measure.dominated.proof-by-egorov -/
theorem byEgorov (hf : ∀ n, Measurable (f n)) (hF : Measurable F)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hg : Integrable g μ) (dom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x) :
    Integrable F μ ∧ Tendsto (fun n => ∫ x, ‖f n x - F x‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  obtain ⟨h, hi, bound⟩ := prepare hf hF lim hg dom
  have pos : 0 ≤ᵐ[μ] g := (dom 0).mono fun _ hx => (norm_nonneg _).trans hx
  let d := fun n x => ‖f n x - F x‖
  have di (n) : Integrable (d n) μ := ((hi n).sub h).norm
  have estimate (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, (∫ x, d n x ∂μ) < 6 * ε := by
    obtain ⟨E, mE, fin, tail⟩ := tight hg pos he
    obtain ⟨δ, hd, ac⟩ := small hg pos he
    obtain ⟨B, sub, mB, size, uniform⟩ := tendstoUniformlyOn_of_ae_tendsto
      (fun n => (hf n).stronglyMeasurable) hF.stronglyMeasurable mE fin
      (lim.mono fun _ hx _ => hx) (ENNReal.ofReal_pos.mpr (half_pos hd))
    have bad := ac B mB (size.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)))
    have twice (n : ℕ) (S : Set X) (hs : (∫ x in S, g x ∂μ) < ε) :
        (∫ x in S, d n x ∂μ) < 2 * ε := by
      have t := integral_mono_ae (di n).integrableOn
        ((hg.const_mul 2).integrableOn (s := S)) (ae_restrict_of_ae (bound n))
      rw [integral_const_mul] at t
      exact t.trans_lt (by linarith)
    let c := ε / (1 + μ.real E)
    have cp : 0 < c := by unfold c; positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform c cp] with n hn
    have good : (∫ x in E \ B, d n x ∂μ) ≤ ε := by
      have t := setIntegral_mono_on (di n).integrableOn
        (integrableOn_const (C := c) (ne_top_of_le_ne_top fin (measure_mono sdiff_subset)))
        (mE.diff mB) (fun x hx => by
          have hx' := hn x hx
          rw [dist_comm, dist_eq_norm] at hx'
          exact hx'.le)
      rw [setIntegral_const, smul_eq_mul] at t
      apply t.trans
      calc
        _ ≤ (1 + μ.real E) * c := by
          gcongr
          exact (measureReal_mono sdiff_subset fin).trans (by linarith)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    rw [setIntegral_sdiff mB (di n).integrableOn sub] at good
    linarith [twice n B bad, twice n Eᶜ tail, integral_add_compl mE (di n)]
  have l1 : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [estimate (ε / 6) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    linarith
  exact ⟨h, l1, finish hi h l1⟩

end Arche.Lessons.MeasureTheory.Dominated
