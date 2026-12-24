import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Regular

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def Approx (μ : Measure X) (A : Set X) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F U, IsClosed F ∧ IsOpen U ∧ F ⊆ A ∧ A ⊆ U ∧ μ (U \ F) < ε

private lemma closedApprox (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (h : IsClosed A) : Approx μ A := by
  intro ε he
  let r (n : ℕ) := 1 / ((n : ℝ)+1)
  let U n := Metric.thickening (r n) A
  have sub (n) : A ⊆ U n := Metric.self_subset_thickening (by unfold r; positivity) _
  have dec : Antitone (fun n => U n \ A) := by
    intro i j ij
    have le : r j ≤ r i := by unfold r; gcongr
    exact fun _ hx => ⟨Metric.thickening_mono le _ hx.1, hx.2⟩
  have empty : (⋂ n, U n \ A) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    apply (mem_iInter.mp hx 0).2
    rw [← h.closure_eq, Metric.mem_closure_iff]
    intro δ hd
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hd)).exists
    obtain ⟨y, hy, d⟩ := Metric.mem_thickening_iff.mp (mem_iInter.mp hx n).1
    exact ⟨y, hy, d.trans hn⟩
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (Metric.isOpen_thickening.measurableSet.diff h.measurableSet).nullMeasurableSet)
    dec ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  exact ⟨A, U n, h, Metric.isOpen_thickening, Subset.rfl, sub n, hn⟩

omit [MetricSpace X] [BorelSpace X] in
private lemma gap {ι : Type*} [Countable ι] {μ : Measure X} (F U : ι → Set X)
    {d : ι → ℝ≥0∞} (err : ∀ i, μ (U i \ F i) < d i) :
    μ ((⋃ i, U i) \ ⋃ i, F i) ≤ ∑' i, d i := by
  rw [iUnion_sdiff]
  apply (measure_iUnion_le _).trans
  apply tsum_le_tsum
  intro i
  exact (measure_mono (show U i \ (⋃ j, F j) ⊆ U i \ F i from
    fun _ h => ⟨h.1, fun k => h.2 (mem_iUnion.mpr ⟨i,k⟩)⟩)).trans (err i).le

/-- ana.measure.regular.proof (a). Borel induction from closed sets. -/
theorem finiteRegular (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (ha : MeasurableSet A) : Approx μ A := by
  have gen : MeasurableSet[MeasurableSpace.generateFrom {S : Set X | IsClosed S}] A := by
    rw [← borel_eq_generateFrom_isClosed, ← BorelSpace.measurable_eq]; exact ha
  refine MeasurableSpace.generateFrom_induction _ (fun S _ => Approx μ S)
    (fun _ hs _ => closedApprox μ hs) (closedApprox μ isClosed_empty) ?_ ?_ A gen
  · intro S _ hs ε he
    obtain ⟨F,U,c,o,l,r,e⟩ := hs ε he
    exact ⟨Uᶜ,Fᶜ,o.isClosed_compl,c.isOpen_compl,compl_subset_compl.mpr r,
      compl_subset_compl.mpr l, by rwa [show Fᶜ \ Uᶜ = U \ F by grind]⟩
  intro s _ hs ε he
  obtain ⟨d,hd,sum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos he.ne').ne' ℕ
  choose F U c o l r e using fun n => hs n (d n) (hd n)
  let V := ⋃ i, U i
  have vo : IsOpen V := isOpen_iUnion o
  have small : μ (V \ ⋃ n, F n) < ε :=
    (gap F U e).trans_lt (sum.trans_le ENNReal.half_le_self)
  have cl (n : ℕ) : IsClosed (accumulate F n) := by
    induction n with
    | zero => simpa [accumulate] using c 0
    | succ n ih => rw [accumulate_succ]; exact ih.union (c _)
  have dec : Antitone (fun n => V \ accumulate F n) :=
    fun _ _ ij _ h => ⟨h.1, fun k => h.2 (monotone_accumulate ij k)⟩
  have lim := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (vo.measurableSet.diff (cl n).measurableSet).nullMeasurableSet)
    dec ⟨0, measure_ne_top _ _⟩
  rw [← sdiff_iUnion, iUnion_accumulate] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds small)).exists
  exact ⟨_, V, cl n, vo, iUnion₂_subset fun i _ => (l i).trans (subset_iUnion s i),
    iUnion_mono r, hn⟩

/-- ana.measure.regular.proof (b). Restrict to overlapping windows around unit strips. -/
theorem realRegular {A : Set ℝ} (ha : MeasurableSet A) : Approx volume A := by
  intro ε he
  obtain ⟨d,hd,sum⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ℤ
  let W (k : ℤ) := Ioo ((k : ℝ)-1) (k+2)
  let B (k : ℤ) := A ∩ Ico (k : ℝ) (k+1)
  have pick (k : ℤ) : ∃ F U, IsClosed F ∧ IsOpen U ∧ F ⊆ B k ∧ B k ⊆ U ∧
      volume (U \ F) < d k := by
    have : IsFiniteMeasure (volume.restrict (W k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; unfold W; rw [Real.volume_Ioo]; finiteness⟩
    obtain ⟨F,U,c,o,l,r,e⟩ := finiteRegular (volume.restrict (W k))
      (show MeasurableSet (B k) from ha.inter measurableSet_Ico) _ (hd k)
    rw [Measure.restrict_apply (o.measurableSet.diff c.measurableSet)] at e
    refine ⟨F,U ∩ W k,c,o.inter isOpen_Ioo,l,?_,?_⟩
    · intro x hx
      exact ⟨r hx, by have := hx.2; simp only [mem_Ico] at this; exact ⟨by linarith, by linarith⟩⟩
    · rwa [show (U ∩ W k) \ F = (U \ F) ∩ W k by grind]
  choose F U c o l r e using pick
  have lf : LocallyFinite F := by
    intro x
    refine ⟨Ioo (x-1) (x+1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋-2) (⌊x⌋+2)).subset ?_⟩
    rintro k ⟨y, hy, hy'⟩
    obtain ⟨a,b⟩ := (l k hy).2
    obtain ⟨p,q⟩ := hy'
    have := Int.floor_le x
    have := Int.lt_floor_add_one x
    constructor <;> apply Int.cast_le (R := ℝ) |>.mp <;> push_cast <;> linarith
  refine ⟨_,_,lf.isClosed_iUnion c,isOpen_iUnion o,iUnion_subset fun k => (l k).trans
    inter_subset_left,?_,(gap F U e).trans_lt sum⟩
  exact fun x hx => mem_iUnion.mpr ⟨⌊x⌋, r _ ⟨hx, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private noncomputable def Pieces (U : Set ℝ) := (connectedComponentIn U '' U : Set (Set ℝ))

private lemma pieces {U : Set ℝ} (o : IsOpen U) :
    Countable (Pieces U) ∧ (⋃ i : Pieces U, i.val) = U ∧
    Pairwise (fun i j : Pieces U => Disjoint i.val j.val) ∧
    ∀ i : Pieces U, IsOpen i.val ∧ IsConnected i.val := by
  have prop (i : Pieces U) : IsOpen i.val ∧ IsConnected i.val := by
    obtain ⟨x,hx,e⟩ := i.property
    rw [← e]
    exact ⟨o.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx⟩
  have dis : Pairwise (fun i j : Pieces U => Disjoint i.val j.val) := by
    intro i j ne
    obtain ⟨x,_,e⟩ := i.property
    obtain ⟨y,_,f⟩ := j.property
    rw [← e, ← f, disjoint_left]
    exact fun z a b => ne (Subtype.ext (e.symm.trans ((connectedComponentIn_eq a).trans
      ((connectedComponentIn_eq b).symm.trans f))))
  refine ⟨Pairwise.countable_of_isOpen_disjoint (s := fun i : Pieces U => i.val)
    dis (fun i => (prop i).1) (fun i => (prop i).2.nonempty), ?_, dis, prop⟩
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    obtain ⟨x,_,e⟩ := i.property
    rw [← e]
    exact connectedComponentIn_subset _ _
  · exact fun x hx => mem_iUnion.mpr ⟨⟨_,x,hx,rfl⟩, mem_connectedComponentIn hx⟩

private lemma boundedInterval {S : Set ℝ} (o : IsOpen S) (c : IsConnected S)
    (fin : volume S ≠ ∞) : S = Ioo (sInf S) (sSup S) := by
  obtain ⟨x,hx⟩ := c.nonempty
  have len {a b} (ha : a ∈ S) (hb : b ∈ S) : b-a ≤ (volume S).toReal := by
    have le := measure_mono (μ := volume) (c.isPreconnected.Icc_subset ha hb)
    rw [Real.volume_Icc] at le
    exact (ENNReal.ofReal_le_iff_le_toReal fin).mp le
  have l : BddBelow S := ⟨x - (volume S).toReal, fun y hy => by linarith [len hy hx]⟩
  have r : BddAbove S := ⟨x + (volume S).toReal, fun y hy => by linarith [len hx hy]⟩
  refine Subset.antisymm ?_ (c.Ioo_csInf_csSup_subset l r)
  rw [← interior_Icc]
  apply o.subset_interior_iff.mpr
  exact fun y hy => ⟨csInf_le l hy, le_csSup r hy⟩

open scoped symmDiff

/-- ana.measure.regular.proof (c). Keep a finite subfamily of the open components. -/
theorem intervals {A : Set ℝ} (ha : MeasurableSet A) (fin : volume A ≠ ∞)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ J : Finset (ℝ × ℝ), volume (A ∆ (⋃ p ∈ J, Ioo p.1 p.2)) < ε := by
  classical
  obtain ⟨F,U,_,o,l,r,e⟩ := realRegular ha _ (ENNReal.half_pos he.ne')
  have small : volume (U \ A) < ε / 2 :=
    (measure_mono (show U \ A ⊆ U \ F from fun _ h => ⟨h.1, fun k => h.2 (l k)⟩)).trans_lt e
  have fu : volume U ≠ ∞ := by
    rw [← measure_sdiff_add_inter U ha, inter_eq_self_of_subset_right r]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_lt small,fin⟩
  obtain ⟨ct,cov,_,prop⟩ := pieces o
  let P (i : Pieces U) := (sInf i.val,sSup i.val)
  have eq (i : Pieces U) : Ioo (P i).1 (P i).2 = i.val :=
    (boundedInterval (prop i).1 (prop i).2 (measure_ne_top_of_subset
      ((subset_iUnion (fun j : Pieces U => j.val) i).trans cov.subset) fu)).symm
  let V (t : Finset (Pieces U)) := ⋃ i ∈ t, i.val
  have dec : Antitone (fun t => U \ V t) := by
    intro s t st x h
    exact ⟨h.1, fun k => h.2 (mem_iUnion₂.mpr (by
      obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp k
      exact ⟨i, st hi, xi⟩))⟩
  have lim := tendsto_measure_iInter_atTop (μ := volume)
    (fun t => (o.measurableSet.diff (show IsOpen (V t) from
      isOpen_biUnion fun i _ => (prop i).1).measurableSet).nullMeasurableSet)
    dec ⟨∅,measure_ne_top_of_subset sdiff_subset fu⟩
  have all : (⋃ t, V t) = U := by
    refine Eq.trans ?_ cov
    exact Subset.antisymm (iUnion_subset fun _ => iUnion₂_subset fun i _ =>
      subset_iUnion _ i) (iUnion_subset fun i => fun x h =>
      mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,by simp,h⟩⟩)
  rw [← sdiff_iUnion, all, Set.sdiff_self, measure_empty] at lim
  obtain ⟨t, ht⟩ := (lim.eventually (gt_mem_nhds (ENNReal.half_pos he.ne'))).exists
  refine ⟨t.image P, ?_⟩
  rw [Finset.set_biUnion_finset_image]
  simp_rw [eq]
  have sub : V t ⊆ U := (subset_iUnion V t).trans all.subset
  have incl : A ∆ V t ⊆ (U \ A) ∪ (U \ V t) := by
    rw [symmDiff_def]; grind
  exact (measure_mono incl).trans_lt ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add small ht).trans_eq (ENNReal.add_halves ε)))


/-- ana.measure.regular.proof. Finite metric measures, Lebesgue measure and finite intervals. -/
theorem regular :
    (∀ μ : Measure X, IsFiniteMeasure μ → ∀ A, MeasurableSet A → Approx μ A) ∧
    (∀ A : Set ℝ, MeasurableSet A → Approx volume A) ∧
    (∀ A : Set ℝ, MeasurableSet A → volume A ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ J : Finset (ℝ × ℝ), volume (A ∆ (⋃ p ∈ J, Ioo p.1 p.2)) < ε) :=
  ⟨fun μ _ _ h => finiteRegular μ h, fun _ => realRegular, fun _ h f _ => intervals h f⟩

end Arche.Lessons.MeasureTheory.Regular
