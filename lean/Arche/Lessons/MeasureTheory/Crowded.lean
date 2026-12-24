import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Crowded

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



/-- ana.measure.crowded.proof. Cut the components by a half-open grid. -/
theorem crowded {A : Set ℝ} (_ha : MeasurableSet A) (pos : 0 < volume A)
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

end Arche.Lessons.MeasureTheory.Crowded
