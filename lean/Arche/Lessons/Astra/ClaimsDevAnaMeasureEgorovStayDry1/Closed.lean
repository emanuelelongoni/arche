import Arche.Lessons.MeasureTheory.Lusin

open MeasureTheory Set
open scoped ENNReal
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Closed

abbrev U := Icc (0:ℝ) 1

theorem dust (F : Set ℝ) (hf : IsClosed F) (sub : F ⊆ U) (ε : ℝ≥0∞) (he : 0 < ε) :
    ∃ K : Set ℝ, (∃ s : Finset (ℝ × ℝ), K = ⋃ p ∈ s, Icc p.1 p.2) ∧
      K ⊆ U \ F ∧ F ∪ K ⊆ U ∧ volume (U \ (F ∪ K)) < ε ∧
      ContinuousOn (F.indicator (fun _ => (1:ℝ))) (F ∪ K) := by
  classical
  have m : MeasurableSet (U \ F) := measurableSet_Icc.inter hf.measurableSet.compl
  have fin : volume (U \ F) ≠ ∞ := ne_top_of_le_ne_top
    (isCompact_Icc.measure_lt_top (μ := volume)).ne (measure_mono sdiff_subset)
  obtain ⟨C,hC,hc,err⟩ := m.exists_isCompact_sdiff_lt fin he.ne'
  have localBall (x : C) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ Fᶜ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hf.isOpen_compl.mem_nhds (hC x.property).2)
  choose r hr outside using localBall
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x : C => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
  let K := ⋃ x ∈ t, U ∩ Metric.closedBall x.val (r x)
  have cl : IsClosed K := isClosed_biUnion_finset fun _ _ =>
    isClosed_Icc.inter Metric.isClosed_closedBall
  have ks : K ⊆ U \ F := by
    intro z hz
    obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp hz
    exact ⟨hx.1,outside x hx.2⟩
  have ck : C ⊆ K := by
    intro z hz
    obtain ⟨x,hx,hh⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_iUnion₂.mpr ⟨x,hx,(hC hz).1,Metric.ball_subset_closedBall hh⟩
  refine ⟨K,?_,ks,union_subset sub (ks.trans sdiff_subset),?_,?_⟩
  · refine ⟨t.image (fun x => (0 ⊔ (x.val-r x),1 ⊓ (x.val+r x))),?_⟩
    simp only [K,U,Real.closedBall_eq_Icc,Icc_inter_Icc,Finset.set_biUnion_finset_image]
  · refine lt_of_le_of_lt (measure_mono ?_) err
    exact fun x hx => ⟨⟨hx.1,fun e => hx.2 (Or.inl e)⟩,fun e => hx.2 (Or.inr (ck e))⟩
  · apply ContinuousOn.union_of_isClosed _ _ hf cl
    · exact (continuousOn_const (c := (1:ℝ))).congr fun x hx => indicator_of_mem hx _
    · exact (continuousOn_const (c := (0:ℝ))).congr fun x hx => indicator_of_notMem (ks hx).2 _

def Good (f : ℝ → ℝ) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set ℝ, IsClosed C ∧ C ⊆ U ∧ volume (U \ C) < ε ∧ ContinuousOn f C

lemma level (f : ℝ → ℝ) (h : ∀ t : ℝ, MeasurableSet {x ∈ U | t < f x}) : Good f := by
  let g := U.indicator f
  have m (t : ℝ) : MeasurableSet {x | t < g x} := by
    have e : {x | t < g x} = {x ∈ U | t < f x} ∪ (Uᶜ ∩ {x : ℝ | t < 0}) := by
      ext x
      by_cases hx : x ∈ U <;> simp only [g,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,indicator,hx] <;> simp
    rw [e]
    exact (h t).union (measurableSet_Icc.compl.inter (by by_cases ht : t < 0 <;> simp [ht]))
  intro ε he
  obtain ⟨C,hc,hv,hg⟩ := Arche.Lessons.MeasureTheory.Lusin.lusin g m he
  refine ⟨C ∩ U,hc.inter isClosed_Icc,inter_subset_right,
    lt_of_le_of_lt (measure_mono (t := Cᶜ) (fun x hx e => hx.2 ⟨e,hx.1⟩)) hv,?_⟩
  exact (hg.mono inter_subset_left).congr fun x hx => (indicator_of_mem hx.2 f).symm

theorem continuous_on_closed :
    (∀ f : ℝ → ℝ, (f '' U).Finite → (∀ y : ℝ, MeasurableSet {x ∈ U | f x = y}) → Good f) ∧
    (∀ f : ℝ → ℝ, (∀ t : ℝ, MeasurableSet {x ∈ U | t < f x}) → Good f) := by
  refine ⟨?_,level⟩
  intro f hf hm
  apply level
  intro t
  let D := f '' U ∩ Ioi t
  have he : {x ∈ U | t < f x} = ⋃ y ∈ D, {x ∈ U | f x = y} := by
    ext x
    refine ⟨fun h => mem_iUnion₂.mpr ⟨f x,⟨⟨x,h.1,rfl⟩,h.2⟩,h.1,rfl⟩,?_⟩
    intro hx
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hx
    exact ⟨h.1,h.2.symm ▸ hy.2⟩
  rw [he]
  exact (hf.inter_of_left _).measurableSet_biUnion fun y _ => hm y

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Closed
