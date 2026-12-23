import Arche.Lessons.LimitTheorems.Martingale
import Arche.Lessons.Martingales.Conditional

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.Closed
open Conditional
open LimitTheorems.Martingale (UI tailMean)

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ M} {X : ℕ → Ω → ℝ} {Y Z : Ω → ℝ}

/-- The means of a martingale over an event known at the time `n` are those of its limit. -/
lemma limitMeans (h : MeasureTheory.Martingale X F μ) (hY : Integrable Y μ)
    (hl : Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂μ) atTop (𝓝 0)) {n : ℕ} {A : Set Ω}
    (hA : MeasurableSet[F n] A) : ∫ ω in A, X n ω ∂μ = ∫ ω in A, Y ω ∂μ := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (means h.integrable hY hl A)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact h.setIntegral_eq hm hA

/-- Step 2. From (b) to (c). -/
lemma closes (h : MeasureTheory.Martingale X F μ) (hY : Integrable Y μ)
    (hl : Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂μ) atTop (𝓝 0)) (n : ℕ) :
    X n =ᵐ[μ] μ[Y | F n] :=
  IsCond.unique (F.le n) hY
    ⟨h.stronglyMeasurable n, h.integrable n, fun _ hA => limitMeans h hY hl hA⟩
    (isCond (F.le n) hY)

omit [IsProbabilityMeasure μ] in
/-- The part of the mean of `|Y|` that comes from values above `s` tends to zero. -/
lemma tail (hm : Measurable Y) (hY : Integrable Y μ) :
    Tendsto (fun s : ℝ => tailMean μ s Y) atTop (𝓝 0) := by
  have hs (s : ℝ) : MeasurableSet {ω | s < |Y ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ)) (μ := μ)
    (F := fun s => {ω | s < |Y ω|}.indicator fun ω => |Y ω|) (f := fun _ => 0) (fun ω => |Y ω|)
    (.of_forall fun s => (hY.abs.indicator (hs s)).aestronglyMeasurable)
    (.of_forall fun s => ae_of_all _ fun ω => by
      by_cases hw : s < |Y ω| <;> simp [hw])
    hY.abs (ae_of_all _ fun ω => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |Y ω|] with s hw
      simp [hw])
  rw [integral_zero] at this
  refine this.congr fun s => ?_
  rw [integral_indicator (hs s)]
  rfl

/-- Step 3. From (c) to (a), with Jensen's inequality and a division of the event. -/
lemma uniform (hY : Integrable Y μ) (hX : ∀ n, StronglyMeasurable[F n] (X n))
    (hc : ∀ n, X n =ᵐ[μ] μ[Y | F n]) : UI μ X := by
  wlog hm : Measurable Y generalizing Y with H
  · have e := hY.1.ae_eq_mk
    exact H ((integrable_congr e).mp hY) (fun n => (hc n).trans (condExp_congr_ae e))
      hY.1.stronglyMeasurable_mk.measurable
  have hi (n) : Integrable (X n) μ := integrable_condExp.congr (hc n).symm
  have cv : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simpa [abs_mul, abs_of_nonneg, ha, hb] using abs_add_le (a * x) (b * y)
  have jen (n) : ∀ᵐ ω ∂μ, |X n ω| ≤ (μ[fun ω => |Y ω| | F n]) ω := by
    filter_upwards [(conditional (F.le n) hY).2.2.2.1 _ cv hY.abs, hc n] with ω h₁ h₂
    rwa [h₂]
  have le (n) {A : Set Ω} (hA : MeasurableSet[F n] A) :
      ∫ ω in A, |X n ω| ∂μ ≤ ∫ ω in A, |Y ω| ∂μ := by
    rw [← (isCond (F.le n) hY.abs).eq A hA]
    exact setIntegral_mono_ae (hi n).abs.integrableOn integrable_condExp.integrableOn (jen n)
  let e := ∫ ω, |Y ω| ∂μ
  have e0 : 0 ≤ e := integral_nonneg fun _ => abs_nonneg _
  have bound (n) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
      tailMean μ r (X n) ≤ tailMean μ s Y + s * e / r := by
    let A := {ω | r < |X n ω|}
    let B := {ω | s < |Y ω|}
    have hA : MeasurableSet[F n] A :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX n).measurable)
    have hB : MeasurableSet B :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
    have hA' := F.le n _ hA
    have prob : μ.real A ≤ e / r := by
      rw [le_div_iff₀ hr, mul_comm]
      have h₁ := setIntegral_mono_on (μ := μ) (integrable_const r).integrableOn
        (hi n).abs.integrableOn hA' (fun ω hw => (show r < |X n ω| from hw).le)
      have h₂ := setIntegral_le_integral (s := A) hY.abs (ae_of_all μ fun _ => abs_nonneg _)
      have h₃ := le n hA
      simp only [setIntegral_const, smul_eq_mul] at h₁
      linarith
    have split : ∫ ω in A, |Y ω| ∂μ ≤ tailMean μ s Y + s * μ.real A := by
      have hb := hY.abs.indicator hB
      have := setIntegral_mono (μ := μ) (s := A) hY.abs.integrableOn
        (hb.add (integrable_const s)).integrableOn (fun ω => by
          by_cases hw : s < |Y ω|
          · simp [B, hw, hs.le]
          · simpa [B, hw] using not_lt.mp hw)
      rw [integral_add' hb.integrableOn (integrable_const s).integrableOn] at this
      have t := setIntegral_le_integral (s := A) hb
        (ae_of_all μ fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω)
      rw [integral_indicator (μ := μ) hB] at t
      simp only [setIntegral_const, smul_eq_mul] at this
      unfold tailMean
      linarith
    calc _ ≤ ∫ ω in A, |Y ω| ∂μ := le n hA
      _ ≤ _ := split
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left prob hs.le
        rw [← mul_div_assoc] at this
        linarith
  intro ε hε
  obtain ⟨s, hs, ht⟩ := ((eventually_gt_atTop 0).and
    ((tail hm hY).eventually (gt_mem_nhds (half_pos hε)))).exists
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (s * e / (ε/2))] with r hr hr' n
  have : s * e / r ≤ ε/2 := by
    rw [div_le_iff₀ (half_pos hε)] at hr'
    rw [div_le_iff₀ hr]
    linarith
  linarith [bound n hr hs]

omit [IsProbabilityMeasure μ] in
/-- Dynkin's lemma: means that agree on the events of all `F n` agree on those they generate. -/
lemma dynkin (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (h : ∀ n A, MeasurableSet[F n] A → ∫ ω in A, Y ω ∂μ = ∫ ω in A, Z ω ∂μ) (A : Set Ω)
    (hA : MeasurableSet[⨆ n, F n] A) : ∫ ω in A, Y ω ∂μ = ∫ ω in A, Z ω ∂μ := by
  have le : ⨆ n, (F n : MeasurableSpace Ω) ≤ M := iSup_le F.le
  have all : ∫ ω, Y ω ∂μ = ∫ ω, Z ω ∂μ := by simpa using h 0 Set.univ MeasurableSet.univ
  have pi : IsPiSystem (⋃ n, {A | MeasurableSet[F n] A}) :=
    isPiSystem_iUnion_of_monotone _ (fun n => @MeasurableSpace.isPiSystem_measurableSet _ (F n))
      fun _ _ hij A hA => F.mono hij A hA
  induction A, hA using MeasurableSpace.induction_on_inter
    (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm pi with
  | empty => simp
  | basic t ht =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact h n t hn
  | compl t ht ih =>
    have a := integral_add_compl (le t ht) hY
    have b := integral_add_compl (le t ht) hZ
    linarith
  | iUnion f hd hf ih =>
    rw [integral_iUnion (fun i => le _ (hf i)) hd hY.integrableOn,
      integral_iUnion (fun i => le _ (hf i)) hd hZ.integrableOn]
    exact tsum_congr ih

/-- Step 4. The limit of the estimates of `Y` is its estimate given all the information. -/
lemma levy (h : MeasureTheory.Martingale X F μ) (hY : Integrable Y μ)
    (hc : ∀ n, X n =ᵐ[μ] μ[Y | F n]) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 ((μ[Y | ⨆ n, F n]) ω))) ∧
      Tendsto (fun n => ∫ ω, |X n ω - (μ[Y | ⨆ n, F n]) ω| ∂μ) atTop (𝓝 0) := by
  obtain ⟨W, _, hW, ha, hl⟩ := (LimitTheorems.Martingale.convergence h).2
    (uniform hY h.stronglyMeasurable hc)
  have le : ⨆ n, (F n : MeasurableSpace Ω) ≤ M := iSup_le F.le
  let V := fun ω => limsup (fun n => X n ω) atTop
  have hV : Measurable[⨆ n, F n] V := Measurable.limsup fun n =>
    (h.stronglyMeasurable n).measurable.mono (le_iSup (fun n => (F n : MeasurableSpace Ω)) n) le_rfl
  have e : W =ᵐ[μ] V := ha.mono fun ω hw => hw.limsup_eq.symm
  have hV' : Integrable V μ := hW.congr e
  have c : IsCond (⨆ n, F n) μ Y V := by
    refine ⟨hV.stronglyMeasurable, hV', dynkin hV' hY fun n A hA => ?_⟩
    rw [setIntegral_congr_ae (F.le n _ hA) (e.symm.mono fun ω hw _ => hw),
      ← limitMeans h hW hl hA, setIntegral_congr_ae (F.le n _ hA) ((hc n).mono fun ω hw _ => hw)]
    exact (isCond (F.le n) hY).eq A hA
  have f := e.trans (c.unique le hY (isCond le hY))
  constructor
  · filter_upwards [ha, f] with ω h₁ h₂
    rwa [← h₂]
  · refine hl.congr fun n => integral_congr_ae (f.mono fun ω hw => ?_)
    simp only [hw]

/-- prob.martingales.closed.proof. Uniform integrability gives a limit in the mean, the limit
closes the martingale, and a closed martingale is uniformly integrable; Dynkin's lemma identifies
the limit. -/
theorem closed (h : MeasureTheory.Martingale X F μ) :
    List.TFAE [UI μ X,
      ∃ Y, Integrable Y μ ∧ Tendsto (fun n => ∫ ω, |X n ω - Y ω| ∂μ) atTop (𝓝 0),
      ∃ Y, Integrable Y μ ∧ ∀ n, X n =ᵐ[μ] μ[Y | F n]] ∧
    ∀ Y, Integrable Y μ → (∀ n, X n =ᵐ[μ] μ[Y | F n]) →
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 ((μ[Y | ⨆ n, F n]) ω))) ∧
      Tendsto (fun n => ∫ ω, |X n ω - (μ[Y | ⨆ n, F n]) ω| ∂μ) atTop (𝓝 0) := by
  refine ⟨?_, fun Y hY hc => levy h hY hc⟩
  tfae_have 1 → 2 := fun hu => by
    obtain ⟨Y, _, hY, _, hl⟩ := (LimitTheorems.Martingale.convergence h).2 hu
    exact ⟨Y, hY, hl⟩
  tfae_have 2 → 3 := fun ⟨Y, hY, hl⟩ => ⟨Y, hY, closes h hY hl⟩
  tfae_have 3 → 1 := fun ⟨_, hY, hc⟩ => uniform hY h.stronglyMeasurable hc
  tfae_finish

end Arche.Lessons.Martingales.Closed
