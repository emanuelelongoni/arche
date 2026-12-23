import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Steinhaus

private lemma truncate {A : Set ℝ} (pos : 0 < volume A) :
    ∃ n : ℕ, 0 < volume (A ∩ Icc (-(n : ℝ)) n) := by
  by_contra! h
  have null := measure_iUnion_null (μ := volume) fun n => nonpos_iff_eq_zero.mp (h n)
  apply pos.ne'
  apply measure_mono_null _ null
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨n,hx,abs_le.mp hn⟩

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

private lemma intervals {A : Set ℝ} (ha : MeasurableSet A) (fin : volume A ≠ ∞)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ J : Finset (ℝ × ℝ), volume (A ∆ (⋃ p ∈ J, Ioo p.1 p.2)) < ε := by
  classical
  obtain ⟨U,r,o,fu',small⟩ := ha.exists_isOpen_sdiff_lt fin (ENNReal.half_pos he.ne').ne'
  have fu := fu'.ne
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

private lemma crowded {A : Set ℝ} (_ha : MeasurableSet A) (pos : 0 < volume A)
    {c η : ℝ} (hc : 0 < c) (hc' : c < 1) (he : 0 < η) :
    ∃ a b : ℝ, a < b ∧ b-a < η ∧
      ENNReal.ofReal c * volume (Icc a b) < volume (A ∩ Icc a b) := by
  obtain ⟨n,hn⟩ := truncate pos
  let B := A ∩ Icc (-(n : ℝ)) n
  have fin : volume B ≠ ∞ := measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_lt_top.ne
  let C := ENNReal.ofReal c
  have cp : C ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have cf : C ≠ ∞ := ENNReal.ofReal_ne_top
  have lt : volume B < volume B / C := by
    rw [ENNReal.lt_div_iff_mul_lt (.inl cp) (.inl cf)]
    apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top fin cf) fin).mp
    rw [ENNReal.toReal_mul, show C.toReal = c from ENNReal.toReal_ofReal hc.le]
    exact mul_lt_of_lt_one_right (ENNReal.toReal_pos hn.ne' fin) hc'
  obtain ⟨U,bu,o,small⟩ := B.exists_isOpen_lt_of_lt _ lt
  have fu : volume U ≠ ∞ := ne_top_of_lt small
  obtain ⟨ct,cov,dis,prop⟩ := pieces o
  let d := η/2
  have hd : 0 < d := half_pos he
  let L (k : ℤ) := (k : ℝ)*d
  let T (p : Pieces U × ℤ) := p.1.val ∩ Ico (L p.2) (L p.2+d)
  have cover : (⋃ p, T p) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun p => inter_subset_left.trans
        ((subset_iUnion (fun i : Pieces U => i.val) p.1).trans cov.subset)
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov.symm ▸ hx : x ∈ ⋃ i : Pieces U, i.val)
    refine mem_iUnion.mpr ⟨(i,⌊x/d⌋), hi, (le_div_iff₀ hd).mp (Int.floor_le _), ?_⟩
    simpa [L,add_mul] using (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x/d))
  have dj : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j ne
    rw [disjoint_left]
    rintro x ⟨a,b,e⟩ ⟨f,g,h⟩
    have ij : i.1 = j.1 := Classical.byContradiction fun neq => disjoint_left.mp (dis neq) a f
    apply ne
    apply Prod.ext ij
    have key (k : ℤ) (p : L k ≤ x) (q : x < L k+d) : ⌊x/d⌋ = k := by
      apply Int.floor_eq_iff.mpr
      exact ⟨(le_div_iff₀ hd).mpr p, (div_lt_iff₀ hd).mpr (by simpa [L,add_mul] using q)⟩
    exact (key _ b e).symm.trans (key _ g h)
  have mt (p) : MeasurableSet (T p) := (prop p.1).1.measurableSet.inter measurableSet_Ico
  obtain ⟨p,hp⟩ : ∃ p, C * volume (T p) < volume (B ∩ T p) := by
    by_contra! h
    have bad : volume B ≤ C * volume U := by
      calc
        _ = volume (⋃ p, B ∩ T p) := by rw [← inter_iUnion,cover,inter_eq_self_of_subset_left bu]
        _ ≤ _ := (measure_iUnion_le _).trans ((tsum_le_tsum h).trans (by
          rw [ENNReal.tsum_mul_left, ← measure_iUnion dj mt, cover]))
    exact ((ENNReal.lt_div_iff_mul_lt (.inl cp) (.inl cf)).mp small).not_ge (by rwa [mul_comm])
  let a := max (sInf p.1.val) (L p.2)
  let b := min (sSup p.1.val) (L p.2+d)
  have eq := boundedInterval (prop p.1).1 (prop p.1).2 (measure_ne_top_of_subset
    ((subset_iUnion (fun j : Pieces U => j.val) p.1).trans cov.subset) fu)
  have sub : T p ⊆ Icc a b := by
    unfold T
    rw [eq]
    exact fun _ h => ⟨max_le h.1.1.le h.2.1, le_min h.1.2.le h.2.2.le⟩
  have rev : Ioo a b ⊆ T p := by
    unfold T
    rw [eq]
    intro x hx
    obtain ⟨h,i⟩ := max_lt_iff.mp hx.1
    obtain ⟨j,k⟩ := lt_min_iff.mp hx.2
    exact ⟨⟨h,j⟩,i.le,k⟩
  have le : volume (Icc a b) ≤ volume (T p) := by
    rw [Real.volume_Icc, ← Real.volume_Ioo]; exact measure_mono rev
  have win := (mul_le_mul_right le C).trans_lt (hp.trans_le (measure_mono
    (inter_subset_inter (show B ⊆ A from inter_subset_left) sub)))
  have ab : a < b := by
    have z := zero_le.trans_lt (win.trans_le (measure_mono inter_subset_right))
    rwa [Real.volume_Icc, ENNReal.ofReal_pos, sub_pos] at z
  refine ⟨a,b,ab, ?_, win⟩
  unfold a b
  linarith [le_max_right (sInf p.1.val) (L p.2),
    min_le_right (sSup p.1.val) (L p.2+d), show d = η/2 from rfl]

private def shift (A : Set ℝ) (t : ℝ) := (fun x => x+t) ⁻¹' A

private lemma invariant (A : Set ℝ) (t : ℝ) : volume (shift A t) = volume A :=
  measure_preimage_add_right volume t A

def Conclusion (A : Set ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∃ x ∈ A, ∃ y ∈ A, x-y = t

/-- ana.measure.steinhaus.proof-by-a-crowded-interval. Use half the interval length. -/
theorem byInterval {A : Set ℝ} (ha : MeasurableSet A) (pos : 0 < volume A) : Conclusion A := by
  obtain ⟨a,b,ab,_,mass⟩ := crowded ha pos (c := 3/4) (η := 1)
    (by norm_num) (by norm_num) zero_lt_one
  let B := A ∩ Icc a b
  refine ⟨(b-a)/2, by linarith, fun t ht => ?_⟩
  have sub : B ∪ shift B t ⊆ Icc (min a (a-t)) (max b (b-t)) := by
    rintro x (h|h)
    · exact ⟨(min_le_left _ _).trans h.2.1,h.2.2.trans (le_max_left _ _)⟩
    · have h' : x+t ∈ Icc a b := h.2
      exact ⟨(min_le_right _ _).trans (by linarith [h'.1]),
        le_trans (by linarith [h'.2] : x ≤ b-t) (le_max_right _ _)⟩
  have overlap : (B ∩ shift B t).Nonempty := by
    by_contra empty
    have dj := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp empty)
    have h := measure_mono (μ := volume) sub
    rw [measure_union dj (show MeasurableSet (shift B t) from
      (ha.inter measurableSet_Icc).preimage (measurable_id.add_const t)), invariant,
      Real.volume_Icc] at h
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)] at mass
    have lt := (ENNReal.add_lt_add mass mass).trans_le h
    rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at lt
    have len : max b (b-t) - min a (a-t) = b-a+|t| := by
      rcases le_total t 0 with h|h
      · rw [abs_of_nonpos h,max_eq_right (by linarith),min_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg h,max_eq_left (by linarith),min_eq_right (by linarith)]; ring
    rw [len] at lt
    exact (not_le_of_gt lt) (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨x,hx,hy⟩ := overlap
  exact ⟨x+t,hy.1,x,hx.1,by ring⟩

open scoped symmDiff

private lemma oneInterval (a b t : ℝ) :
    volume (Ioo a b ∆ shift (Ioo a b) t) ≤ ENNReal.ofReal (2*|t|) := by
  let L (x : ℝ) := Icc (min x (x-t)) (max x (x-t))
  have sub : Ioo a b ∆ shift (Ioo a b) t ⊆ L a ∪ L b := by
    intro x
    simp only [symmDiff_def, mem_union, Set.mem_sdiff, shift, mem_preimage, mem_Ioo,
      L, mem_Icc, min_le_iff, le_max_iff]
    grind
  have len (x) : volume (L x) = ENNReal.ofReal |t| := by
    unfold L
    rw [Real.volume_Icc]
    congr 1
    rcases le_total t 0 with h|h
    · rw [abs_of_nonpos h,max_eq_right (by linarith),min_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h,max_eq_left (by linarith),min_eq_right (by linarith)]; ring
  apply (measure_mono sub).trans
  apply (measure_union_le _ _).trans
  rw [len,len,two_mul,ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]

private def family (J : Finset (ℝ × ℝ)) := ⋃ p ∈ J, Ioo p.1 p.2

private lemma many (J : Finset (ℝ × ℝ)) (t : ℝ) :
    volume (family J ∆ shift (family J) t) ≤ ENNReal.ofReal (J.card * (2*|t|)) := by
  have sub : family J ∆ shift (family J) t ⊆
      ⋃ p ∈ J, Ioo p.1 p.2 ∆ shift (Ioo p.1 p.2) t := by
    intro x
    simp only [symmDiff_def, family, shift, mem_union, Set.mem_sdiff, mem_preimage, mem_iUnion]
    rintro (⟨⟨p,hp,h⟩,g⟩|⟨⟨p,hp,h⟩,g⟩)
    · exact ⟨p,hp,Or.inl ⟨h,fun k => g ⟨p,hp,k⟩⟩⟩
    · exact ⟨p,hp,Or.inr ⟨h,fun k => g ⟨p,hp,k⟩⟩⟩
  apply (measure_mono sub).trans
  apply (measure_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun p _ => oneInterval p.1 p.2 t)).trans
  simp [ENNReal.ofReal_mul, nsmul_eq_mul]

private lemma shiftLimit {B : Set ℝ} (mb : MeasurableSet B) (fin : volume B ≠ ∞) :
    Tendsto (fun t => volume (B ∆ shift B t)) (𝓝 0) (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a h => (not_lt_of_ge zero_le h).elim, ?_⟩
  intro b hb
  obtain ⟨J,err⟩ := intervals mb fin (ENNReal.half_pos (ENNReal.half_pos hb.ne').ne')
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal (J.card * (2*|t|))) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (show ContinuousAt (fun t : ℝ => (J.card : ℝ) * (2*|t|)) 0 by fun_prop)
  filter_upwards [lim.eventually (gt_mem_nhds (ENNReal.half_pos hb.ne'))] with t ht
  have same : volume (shift (family J) t ∆ shift B t) < b/2/2 := by
    rw [symmDiff_comm]
    exact (invariant (B ∆ family J) t).trans_lt err
  apply (measure_symmDiff_le B (family J) _).trans_lt
  apply (add_le_add le_rfl (measure_symmDiff_le _ (shift (family J) t) _)).trans_lt
  rw [← add_assoc, add_right_comm]
  exact (ENNReal.add_lt_add ((ENNReal.add_lt_add err same).trans_eq (ENNReal.add_halves _))
    ((many J t).trans_lt ht)).trans_eq (ENNReal.add_halves _)

/-- ana.measure.steinhaus.proof-by-convolution. Continuity of overlap at zero. -/
theorem byConvolution {A : Set ℝ} (ha : MeasurableSet A) (pos : 0 < volume A) : Conclusion A := by
  obtain ⟨n,hn⟩ := truncate pos
  let B := A ∩ Icc (-(n : ℝ)) n
  let h (t : ℝ) := volume (B ∩ shift B t)
  have z : h 0 = volume B := by simp [h,shift]
  have finish (cont : ContinuousAt h 0) : Conclusion A := by
    obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp
      (cont.preimage_mem_nhds (lt_mem_nhds (show 0 < h 0 by rw [z]; exact hn)))
    refine ⟨δ,hd,fun t ht => ?_⟩
    have ph : 0 < h t := ball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero ph.ne'
    exact ⟨x+t,hy.1,x,hx.1,by ring⟩
  apply finish
  have mb : MeasurableSet B := ha.inter measurableSet_Icc
  have fin : volume B ≠ ∞ := measure_ne_top_of_subset inter_subset_right isCompact_Icc.measure_lt_top.ne
  have bound (t : ℝ) : volume B ≤ volume (B ∆ shift B t) + h t := by
    have m : MeasurableSet (shift B t) := mb.preimage (measurable_id.add_const t)
    exact (measure_sdiff_add_inter B m).symm.trans_le
      (add_le_add (measure_mono (by rw [symmDiff_def]; exact subset_union_left)) le_rfl)
  have lim := shiftLimit mb fin
  rw [ContinuousAt,z]
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [lim.eventually (gt_mem_nhds (tsub_pos_iff_lt.mpr hb))] with t ht
    exact lt_of_not_ge fun bad => ht.not_ge (tsub_le_iff_right.mpr
      ((bound t).trans (add_le_add le_rfl bad)))
  · intro b hb
    exact Eventually.of_forall fun _ => (measure_mono inter_subset_left).trans_lt hb

end Arche.Lessons.MeasureTheory.Steinhaus
