import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal symmDiff

namespace Arche.Lessons.Astra.ClaimsMeasure1.Cut

abbrev C := AddCircle (1 : ℝ)
abbrev turn : ℝ → C := QuotientAddGroup.mk

/-- All choices of endpoints are allowed. A zero width open arc pads finite covers. -/
structure Arc where
  a : ℝ
  b : ℝ
  pts : Set C
  lo : turn '' Ioo a b ⊆ pts
  hi : pts ⊆ turn '' Icc a b

noncomputable def Arc.cost (I : Arc) := ENNReal.ofReal (min 1 (I.b - I.a))

noncomputable def price (A : Set C) : ℝ≥0∞ :=
  ⨅ f : ℕ → Arc, ⨅ _ : A ⊆ ⋃ i, (f i).pts, ∑' i, (f i).cost

def Nearly (A : Set C) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ (f : ℕ → Arc) (n : ℕ),
    price (A ∆ (⋃ i < n, (f i).pts)) < ε

lemma Arc.meas (I : Arc) : MeasurableSet I.pts := by
  let U := turn '' Ioo I.a I.b
  have ho : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have h : I.pts \ U ⊆ {turn I.a, turn I.b} := by
    rintro x ⟨hx, hn⟩
    obtain ⟨t, ⟨ha,hb⟩, rfl⟩ := I.hi hx
    rcases ha.eq_or_lt with rfl|ha
    · simp
    rcases hb.eq_or_lt with rfl|hb
    · simp
    exact (hn ⟨t, ⟨ha,hb⟩, rfl⟩).elim
  have hf := ((Set.finite_singleton (turn I.b)).insert (turn I.a)).subset h
  simpa [sdiff_union_of_subset (show U ⊆ I.pts from I.lo)] using
    hf.measurableSet.union ho.measurableSet

lemma Arc.bound (I : Arc) : volume I.pts ≤ I.cost := by
  have hs : I.pts ⊆ Metric.closedBall (turn ((I.a + I.b)/2)) ((I.b - I.a)/2) := by
    intro x hx
    obtain ⟨t, ⟨ha,hb⟩, rfl⟩ := I.hi hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    change ‖(t : C) - (((I.a + I.b)/2 : ℝ) : C)‖ ≤ _
    rw [← AddCircle.coe_sub]
    apply le_trans QuotientAddGroup.norm_mk_le_norm
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  apply (measure_mono hs).trans
  rw [AddCircle.volume_closedBall, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_rfl

lemma real_cover (S : Set ℝ) : price (turn '' S) ≤ volume S := by
  rw [Real.volume_val]
  change _ ≤ (OuterMeasure.ofFunction StieltjesFunction.id.length StieltjesFunction.id.length_empty) S
  rw [OuterMeasure.ofFunction_apply]
  refine le_iInf fun t => le_iInf fun ht => ENNReal.le_of_forall_pos_le_add fun ε hε hf => ?_
  obtain ⟨δ, hp, hd⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
  have h (i : ℕ) : ∃ I : Arc, turn '' t i ⊆ I.pts ∧
      I.cost ≤ StieltjesFunction.id.length (t i) + δ i := by
    have hl := ENNReal.lt_add_right ((le_tsum _ i).trans_lt hf).ne
      (ENNReal.coe_pos.mpr (hp i)).ne'
    conv at hl => lhs; rw [StieltjesFunction.length_eq]
    simp only [iInf_lt_iff, StieltjesFunction.id_apply] at hl
    obtain ⟨a,b,hs,hh⟩ := hl
    refine ⟨⟨a,b,turn '' Icc a b, image_mono Ioo_subset_Icc_self, Subset.rfl⟩,
      image_mono ?_, (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hh.le⟩
    intro x hx
    exact Ioc_subset_Icc_self (hs ⟨hx, not_isBot x⟩)
  choose g hg hb using h
  have hcov : turn '' S ⊆ ⋃ i, (g i).pts := by
    exact (image_mono ht).trans (by rw [image_iUnion]; exact iUnion_mono hg)
  refine (iInf_le_of_le g (iInf_le _ hcov)).trans ?_
  apply (tsum_le_tsum hb).trans
  rw [tsum_add]
  exact add_le_add le_rfl hd.le

theorem price_eq (A : Set C) : price A = volume A := by
  apply le_antisymm
  · let U := toMeasurable volume A
    have h := AddCircle.add_projection_respects_measure 1 0 (measurableSet_toMeasurable volume A)
    have hc : A ⊆ turn '' (turn ⁻¹' U ∩ Ioc 0 (0+1)) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := (show x ∈ turn '' Ioc 0 (0+1) by
        rw [show turn '' Ioc 0 (0+1) = univ from AddCircle.coe_image_Ioc_eq 1 0]; trivial)
      exact ⟨t, ⟨subset_toMeasurable volume A hx, ht⟩, rfl⟩
    rw [measure_toMeasurable] at h
    rw [h]
    exact le_trans (biInf_mono fun _ h' => hc.trans h') (real_cover _)
  · refine le_iInf fun f => le_iInf fun hf => (measure_mono hf).trans ?_
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => (f i).bound)


lemma cut_null (A : Set C) (h : price A + price Aᶜ = 1) : NullMeasurableSet A volume := by
  rw [price_eq, price_eq] at h
  let K := (toMeasurable volume Aᶜ)ᶜ
  have hk : MeasurableSet K := (measurableSet_toMeasurable _ _).compl
  have hsub : K ⊆ A := compl_subset_comm.mp (subset_toMeasurable volume Aᶜ)
  have he : volume K + volume Aᶜ = 1 := by
    have := measure_add_measure_compl (μ := volume) hk
    simpa [K, UnitAddCircle.measure_univ] using this
  have hv := (ENNReal.add_left_inj (measure_ne_top volume Aᶜ)).mp (h.trans he.symm)
  exact hk.nullMeasurableSet.congr
    (ae_eq_of_subset_of_measure_ge hsub hv.le hk.nullMeasurableSet (measure_ne_top _ _))

lemma null_nearly (A : Set C) (ha : NullMeasurableSet A volume) : Nearly A := by
  intro ε hp
  have hδ := ENNReal.half_pos hp.ne'
  have hex : price A < volume A + ε/2 := by
    rw [price_eq]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne'
  simp only [price, iInf_lt_iff] at hex
  obtain ⟨f, hf, he⟩ := hex
  let U := ⋃ i, (f i).pts
  let E (n : ℕ) := ⋃ i < n, (f i).pts
  have hu : volume U < volume A + ε/2 :=
    lt_of_le_of_lt ((measure_iUnion_le _).trans (tsum_le_tsum fun i => (f i).bound)) he
  have he1 := measure_sdiff_lt_of_lt_add ha hf (measure_ne_top _ _) hu
  have hm : Monotone E := by
    intro m n h
    exact iUnion₂_mono' fun i hi => ⟨i, lt_of_lt_of_le hi h, Subset.rfl⟩
  have hU : (⋃ n, E n) = U := by
    ext x
    simp only [E, U, mem_iUnion]
    exact ⟨fun ⟨_,i,_,h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨i+1,i,Nat.lt_succ_self _,h⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [hU] at ht
  obtain ⟨n, hn⟩ := ((ht.add_const (ε/2)).eventually
    (lt_mem_nhds (ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne'))).exists
  have hen : E n ⊆ U := hU ▸ subset_iUnion E n
  have hn' : MeasurableSet (E n) := MeasurableSet.biUnion (Set.to_countable {i | i < n}) fun i _ => (f i).meas
  have he2 := measure_sdiff_lt_of_lt_add hn'.nullMeasurableSet hen (measure_ne_top volume _) hn
  refine ⟨f,n,?_⟩
  rw [price_eq]
  have hsub : A ∆ E n ⊆ (U \ A) ∪ (U \ E n) := by
    rw [symmDiff_def]
    change A ⊆ U at hf
    grind
  exact lt_of_le_of_lt ((measure_mono hsub).trans (measure_union_le _ _))
    ((ENNReal.add_lt_add he1 he2).trans_eq (ENNReal.add_halves _))

theorem one_cut (A : Set C) : price A + price Aᶜ = 1 ↔ Nearly A := by
  refine ⟨fun h => null_nearly A (cut_null A h), fun ha => ?_⟩
  rw [price_eq, price_eq, ← UnitAddCircle.measure_univ]
  apply le_antisymm _ (by simpa using measure_union_le (μ := volume) A Aᶜ)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hp _
  obtain ⟨f,n,he⟩ := ha _ (ENNReal.half_pos (ENNReal.coe_pos.mpr hp).ne')
  rw [price_eq] at he
  let E := ⋃ i < n, (f i).pts
  have hm : MeasurableSet E := MeasurableSet.biUnion (Set.to_countable {i | i < n}) fun i _ => (f i).meas
  have hs : A ⊆ E ∪ (A ∆ E) := by rw [symmDiff_def]; grind
  have ht : Aᶜ ⊆ Eᶜ ∪ (A ∆ E) := by rw [symmDiff_def]; grind
  calc
    _ ≤ (volume E + ↑ε/2) + (volume Eᶜ + ↑ε/2) :=
      add_le_add (((measure_mono hs).trans (measure_union_le _ _)).trans (add_le_add le_rfl he.le))
        (((measure_mono ht).trans (measure_union_le _ _)).trans (add_le_add le_rfl he.le))
    _ = _ := by rw [add_add_add_comm, measure_add_measure_compl hm, ENNReal.add_halves]

theorem nearly_null (A : Set C) (h : Nearly A) : NullMeasurableSet A volume :=
  cut_null A ((one_cut A).mpr h)

theorem certificate :
    (∀ A : Set C, price A + price Aᶜ = 1 ↔ Nearly A) ∧
    (∀ A : ℕ → Set C, (∀ i, Nearly (A i)) → Nearly (⋃ i, A i)) ∧
    (∀ A : ℕ → Set C, (∀ i, Nearly (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
      price (⋃ i, A i) = ∑' i, price (A i)) := by
  refine ⟨one_cut, fun A h => null_nearly _ (NullMeasurableSet.iUnion
    fun i => nearly_null _ (h i)), fun A h hd => ?_⟩
  simp only [price_eq]
  exact measure_iUnion₀ (fun _ _ hne => (hd hne).aedisjoint) (fun i => nearly_null _ (h i))

end Arche.Lessons.Astra.ClaimsMeasure1.Cut
