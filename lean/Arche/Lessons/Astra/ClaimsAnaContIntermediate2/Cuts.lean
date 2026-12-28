import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Cuts

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Interval

noncomputable abbrev Earth := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

lemma between_values {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (x y : X) (c : ℝ) (hc : c ∈ [[f x, f y]]) :
    ∃ z, f z = c := by
  rcases mem_uIcc.mp hc with h | h
  · exact intermediate_value_univ x y hf h
  · exact intermediate_value_univ y x hf h

theorem connected :
    (∀ {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (f : X → ℝ),
      Continuous f → ∀ x y c, c ∈ [[f x, f y]] → ∃ z, f z = c) ∧
    ConnectedSpace Earth ∧
    ∀ f : Earth → ℝ, Continuous f → ∀ x y c, c ∈ [[f x, f y]] → ∃ z, f z = c := by
  have hc : ConnectedSpace Earth :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3)) (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ (by norm_num))
  exact ⟨fun f => between_values f, hc, fun f => between_values f⟩

theorem range {a b : ℝ} (hab : a ≤ b) (f : Icc a b → ℝ) (hf : Continuous f) :
    ∃ m M : ℝ, m ≤ M ∧ Set.range f = Icc m M := by
  have ne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hc : ConnectedSpace (Icc a b) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hab)
  have he := eq_Icc_of_connected_compact (isConnected_range hf) (isCompact_range hf)
  exact ⟨_, _, nonempty_Icc.mp (he ▸ Set.range_nonempty f), he⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A cut line has area zero, wherever the knife is placed. -/
lemma off_line (u : Plane) (hu : ‖u‖ = 1) (s : ℝ) :
    ∀ᵐ x ∂volume, ⟪x, u⟫ ≠ s := by
  let L : AffineSubspace ℝ Plane := {
    carrier := {x | ⟪x, u⟫ = s}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
        real_inner_smul_left, inner_sub_left] at *
      rw [hx, hy, hz]
      ring }
  have ne : L ≠ ⊤ := by
    intro e
    have all (x : Plane) : ⟪x, u⟫ = s := show x ∈ L by rw [e]; trivial
    have h := (all u).trans (all 0).symm
    simp [hu] at h
  apply ae_iff.mpr
  simpa only [not_not] using (show volume {x | ⟪x, u⟫ = s} = 0 from
    Measure.addHaar_affineSubspace volume L ne)

noncomputable def area (K : Set Plane) (u : Plane) (s : ℝ) :=
  volume.real (K ∩ {x | ⟪x, u⟫ ≤ s})

noncomputable def fraction (K : Set Plane) (u : Plane) (s : ℝ) :=
  area K u s / volume.real K

lemma area_continuous (K : Set Plane) (hK : NullMeasurableSet K volume) (hb : Bornology.IsBounded K)
    (u : Plane) (hu : ‖u‖ = 1) : Continuous (area K u) := by
  let F (s : ℝ) := (K ∩ {x | ⟪x, u⟫ ≤ s}).indicator (1 : Plane → ℝ)
  have hm (s : ℝ) : NullMeasurableSet (K ∩ {x | ⟪x, u⟫ ≤ s}) volume :=
    hK.inter (isClosed_le (continuous_id.inner continuous_const) continuous_const).measurableSet.nullMeasurableSet
  have eq : area K u = fun s => ∫ x, F s x := by
    funext s
    unfold F area
    rw [integral_indicator₀ (hm s)]
    simp [Pi.one_def, setIntegral_const]
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := F s)
    (K.indicator (1 : Plane → ℝ))
  · exact Eventually.of_forall fun t =>
      stronglyMeasurable_one.aestronglyMeasurable.indicator₀ (hm t)
  · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
    by_cases hx : x ∈ K <;> by_cases ht : ⟪x, u⟫ ≤ t <;> simp [F, hx, ht]
  · exact (integrable_indicator_iff₀ hK).mpr (integrableOn_const hb.measure_lt_top.ne)
  · filter_upwards [off_line u hu s] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with h | h
    · filter_upwards [lt_mem_nhds h] with t ht
      by_cases hk : x ∈ K <;> simp [F, hk, h.le, ht.le]
    · filter_upwards [gt_mem_nhds h] with t ht
      simp [F, h.not_ge, ht.not_ge]

theorem cake (K : Set Plane) (hK : NullMeasurableSet K volume) (hb : Bornology.IsBounded K)
    (hp : 0 < volume.real K) (u : Plane) (hu : ‖u‖ = 1) :
    Continuous (fraction K u) ∧
    ∃ a b : ℝ, a < b ∧ fraction K u a = 0 ∧ fraction K u b = 1 ∧
    ∃ s ∈ Icc a b, fraction K u s = 1/2 := by
  have hc : Continuous (fraction K u) := (area_continuous K hK hb u hu).div_const _
  obtain ⟨R, hr, hR⟩ := hb.exists_pos_norm_le
  have bound (x : Plane) (hx : x ∈ K) : |⟪x, u⟫| ≤ R := by
    have h := abs_real_inner_le_norm x u
    rw [hu, mul_one] at h
    exact h.trans (hR x hx)
  have low : fraction K u (-R-1) = 0 := by
    have he : K ∩ {x | ⟪x, u⟫ ≤ -R-1} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have h : ⟪x, u⟫ ≤ -R-1 := hx.2
      linarith [(abs_le.mp (bound x hx.1)).1]
    simp [fraction, area, he]
  have high : fraction K u R = 1 := by
    have he : K ∩ {x | ⟪x, u⟫ ≤ R} = K :=
      inter_eq_self_of_subset_left fun x hx => (abs_le.mp (bound x hx)).2
    rw [fraction, area, he, div_self hp.ne']
  have lt : -R-1 < R := by linarith
  refine ⟨hc, _, _, lt, low, high, ?_⟩
  exact intermediate_value_Icc lt.le hc.continuousOn (by rw [low, high]; norm_num)

end Arche.Lessons.Astra.ClaimsAnaContIntermediate2.Cuts
