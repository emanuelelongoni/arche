import Mathlib
import Arche.Lessons.LimitTheorems.ZeroOne
open MeasureTheory ProbabilityTheory Filter Set FormalMultilinearSeries
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.Radius

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

def R (X : ℕ → Ω → ℝ) (ω : Ω) := (ofScalars ℝ (fun i => X i ω)).radius

omit M in
lemma tail (X : ℕ → Ω → ℝ) (n : ℕ) :
    Measurable[⨆ i ∈ Ici n, MeasurableSpace.comap (X i) inferInstance] (R X) := by
  let m := ⨆ i ∈ Ici n, MeasurableSpace.comap (X i) inferInstance
  have hx (i : ℕ) (hi : n ≤ i) : Measurable[m] (X i) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Ici n) =>
      MeasurableSpace.comap (X j) inferInstance) i hi)
  have he : R X = fun ω => (⨅ k : ℕ, ⨆ j : ℕ,
      ((‖X (j+k+n) ω‖₊ ^ (1 / ((j+k+n:ℕ) : ℝ)) : ℝ≥0) : ℝ≥0∞))⁻¹ := by
    funext ω
    unfold R
    rw [← inv_inv (ofScalars ℝ (fun i => X i ω)).radius, radius_inv_eq_limsup, ← limsup_nat_add _ n,
      limsup_eq_iInf_iSup_of_nat']
    have hn (i : ℕ) : ‖ofScalars ℝ (fun j => X j ω) i‖₊ = ‖X i ω‖₊ :=
      NNReal.eq (ofScalars_norm _ _ _)
    simp only [hn]
  rw [he]
  let _ := m
  apply Measurable.inv
  apply Measurable.iInf
  intro k
  apply Measurable.iSup
  intro j
  have := hx (j+k+n) (by omega)
  fun_prop

lemma constant (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) :
    ∃ c : ℝ≥0∞, ∀ᵐ ω ∂μ, R X ω = c := by
  let A := fun t => {ω | R X ω ≤ t}
  have hA (t) : MeasurableSet (A t) := by
    have le : (⨆ i ∈ Ici 0, MeasurableSpace.comap (X i) inferInstance) ≤ M :=
      iSup₂_le fun i _ => (hm i).comap_le
    exact measurableSet_le ((tail X 0).mono le le_rfl) measurable_const
  have z (t) : μ (A t) = 0 ∨ μ (A t) = 1 := by
    apply ZeroOne.tailEvent (m := fun i => MeasurableSpace.comap (X i) inferInstance)
      (fun i => (hm i).comap_le) hi
    intro n
    exact measurableSet_le (tail X n) measurable_const
  let S := {t | μ (A t) = 1}
  refine ⟨sInf S, ?_⟩
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  have ev (t : ℝ≥0∞) : ∀ᵐ ω ∂μ, R X ω ≤ t ↔ t ∈ S := by
    rcases z t with h | h
    · filter_upwards [ae_iff.mpr (show μ {ω | ¬ R X ω > t} = 0 by simpa [not_lt] using h)]
        with ω hw
      simp [S,h,not_le.mpr hw]
    · filter_upwards [(mem_ae_iff_prob_eq_one (hA t)).mpr h] with ω hw
      exact iff_of_true hw h
  filter_upwards [(ae_ball_iff hD).mpr fun t _ => ev t] with ω hw
  apply le_antisymm
  · by_contra! h
    obtain ⟨t,ht,hl,hu⟩ := hd.exists_between h
    obtain ⟨u,hU,hu'⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨⊤, by simp [S,A]⟩) hl
    have htS : t ∈ S := by
      change μ (A t) = 1
      apply le_antisymm prob_le_one
      rw [← (show μ (A u) = 1 from hU)]
      exact measure_mono fun x hx => le_trans hx hu'.le
    exact hu.not_ge ((hw t ht).mpr htS)
  · by_contra! h
    obtain ⟨t,ht,hl,hu⟩ := hd.exists_between h
    exact hu.not_ge (sInf_le ((hw t ht).mp hl.le))


omit [IsProbabilityMeasure μ] in
lemma large (hx : ¬ (X 0 =ᵐ[μ] fun _ => 0)) :
    ∃ δ : ℝ, 0 < δ ∧ μ {ω | δ ≤ ‖X 0 ω‖} ≠ 0 := by
  by_contra! h
  apply hx
  have he (n : ℕ) : ∀ᵐ ω ∂μ, ‖X 0 ω‖ < 1 / ((n:ℝ)+1) := by
    rw [ae_iff]
    simp only [not_lt]
    exact h _ (by positivity)
  filter_upwards [ae_all_iff.mpr he] with ω hw
  by_contra hn
  obtain ⟨n,hε⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
  exact (hw n).not_ge hε.le

lemma special (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hx : ¬ (X 0 =ᵐ[μ] fun _ => 0)) (hb : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖X 0 ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, R X ω = 1 := by
  obtain ⟨C,hC⟩ := hb
  have b (i : ℕ) : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ C := by
    rw [ae_iff] at hC ⊢
    exact ((hid i).measure_preimage_eq
      (s := {x : ℝ | ¬ ‖x‖ ≤ C}) (measurableSet_le measurable_id.norm measurable_const).compl).trans hC
  have low : ∀ᵐ ω ∂μ, 1 ≤ R X ω := by
    filter_upwards [ae_all_iff.mpr b] with ω hw
    unfold R
    apply le_radius_of_bound _ C (r := 1)
    intro n
    simpa [ofScalars_norm] using hw n
  obtain ⟨δ,hδ,hd⟩ := large hx
  let A := {x : ℝ | δ ≤ ‖x‖}
  have ma : MeasurableSet A := measurableSet_le measurable_const measurable_id.norm
  let s := fun i => X i ⁻¹' A
  have ms : ∀ i, MeasurableSet (s i) := fun i => hm i ma
  have ind : iIndepSet s μ := by
    apply (iIndepSet_iff_meas_biInter ms).mpr
    intro I
    exact hi.measure_inter_preimage_eq_mul I (sets := fun _ => A) (fun _ _ => ma)
  have div : ∑' i, μ (s i) = ∞ := by
    have e (i : ℕ) : μ (s i) = μ (s 0) := (hid i).measure_preimage_eq ma
    simp_rw [e]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hd
  have bc := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup ms)).mpr
    (measure_limsup_eq_one ms ind div)
  filter_upwards [low,bc] with ω hl hw
  apply le_antisymm _ hl
  by_contra! h
  have hs := (ofScalars ℝ (fun i => X i ω)).summable_norm_mul_pow (r := 1) h
  have ht : Tendsto (fun n => ‖X n ω‖) atTop (𝓝 0) := by
    simpa [ofScalars_norm] using hs.tendsto_atTop_zero
  exact (mem_limsup_iff_frequently_mem.mp hw) (ht.eventually (gt_mem_nhds hδ) |>.mono
    fun i hi' => show ω ∉ s i from not_le.mpr hi')

/-- x.prob.limits.radius.solution. The radius is constant, and is one in the bounded iid case. -/
theorem radiusResult (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) :
    (∃ c : ℝ≥0∞, ∀ᵐ ω ∂μ, R X ω = c) ∧
    ((∀ i, IdentDistrib (X i) (X 0) μ μ) → ¬ (X 0 =ᵐ[μ] fun _ => 0) →
      (∃ C : ℝ, ∀ᵐ ω ∂μ, ‖X 0 ω‖ ≤ C) → ∀ᵐ ω ∂μ, R X ω = 1) :=
  ⟨constant hm hi, special hm hi⟩

end Arche.Lessons.LimitTheorems.Radius