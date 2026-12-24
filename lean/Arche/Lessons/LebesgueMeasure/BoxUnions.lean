import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Finite unions of closed boxes without common interior points, and how a
hyperplane cuts them. This is the geometric part of step 2 of
ana.lebesgue.brunn-minkowski.proof. -/

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.BoxUnions

open scoped Pointwise
variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℝ

/-- A finite family of boxes, each given by its lower and its upper corner. -/
abbrev Family (n : ℕ) := Finset (Space n × Space n)

/-- The union of the closed boxes of the family. -/
def body (S : Family n) : Set (Space n) := ⋃ p ∈ S, Icc p.1 p.2

/-- All boxes have positive volume, and two of them have no common interior point. -/
def Good (S : Family n) : Prop :=
  (∀ p ∈ S, ∀ i, p.1 i < p.2 i) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (interior (Icc p.1 p.2)) (interior (Icc q.1 q.2))

lemma compactBody (S : Family n) : IsCompact (body S) :=
  S.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

lemma volumePos {S : Family n} (g : Good S) (h : S.Nonempty) : 0 < volume.real (body S) := by
  obtain ⟨p,hp⟩ := h
  have pos : 0 < volume.real (Icc p.1 p.2) := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal fun i => (g.1 p hp i).le]
    exact Finset.prod_pos fun i _ => sub_pos.mpr (g.1 p hp i)
  exact pos.trans_le (measureReal_mono (subset_biUnion_of_mem (u := fun p => Icc p.1 p.2) hp)
    (compactBody S).measure_lt_top.ne)

/-- Two boxes without common interior point have sides without one in some direction. -/
lemma separated {p q : Space n × Space n} (hp : ∀ i, p.1 i < p.2 i) (hq : ∀ i, q.1 i < q.2 i)
    (d : Disjoint (interior (Icc p.1 p.2)) (interior (Icc q.1 q.2))) :
    ∃ i, p.2 i ≤ q.1 i ∨ q.2 i ≤ p.1 i := by
  by_contra! h
  have inner (a b : Space n) : interior (Icc a b) = univ.pi fun i => Ioo (a i) (b i) := by
    rw [← pi_univ_Icc,interior_pi_set finite_univ]
    simp
  rw [inner,inner] at d
  have lt (i) : max (p.1 i) (q.1 i) < min (p.2 i) (q.2 i) :=
    max_lt (lt_min (hp i) (h i).2) (lt_min (h i).1 (hq i))
  choose z hz using fun i => exists_between (lt i)
  refine Set.disjoint_left.mp d (show z ∈ _ from fun i _ => ?_) (fun i _ => ?_)
  · exact ⟨(le_max_left _ _).trans_lt (hz i).1,(hz i).2.trans_le (min_le_left _ _)⟩
  · exact ⟨(le_max_right _ _).trans_lt (hz i).1,(hz i).2.trans_le (min_le_right _ _)⟩

/-- The parts with `x i ≥ c`, where parts without volume are left out. -/
noncomputable def upper (i : Fin n) (c : ℝ) (S : Family n) : Family n :=
  (S.filter fun p => c < p.2 i).image fun p => (Function.update p.1 i (max (p.1 i) c),p.2)

/-- The parts with `x i ≤ c`, where parts without volume are left out. -/
noncomputable def lower (i : Fin n) (c : ℝ) (S : Family n) : Family n :=
  (S.filter fun p => p.1 i < c).image fun p => (p.1,Function.update p.2 i (min (p.2 i) c))

private lemma upperBox (i : Fin n) (c : ℝ) (p : Space n × Space n) :
    Icc (Function.update p.1 i (max (p.1 i) c)) p.2 = Icc p.1 p.2 ∩ {x | c ≤ x i} := by
  ext x
  simp only [mem_Icc,mem_inter_iff,mem_ofPred_eq,update_le_iff,max_le_iff]
  constructor
  · rintro ⟨⟨⟨h,hc⟩,k⟩,l⟩
    refine ⟨⟨fun j => ?_,l⟩,hc⟩
    by_cases e : j = i
    · exact e ▸ h
    · exact k j e
  · rintro ⟨⟨h,l⟩,hc⟩
    exact ⟨⟨⟨h i,hc⟩,fun j _ => h j⟩,l⟩

private lemma lowerBox (i : Fin n) (c : ℝ) (p : Space n × Space n) :
    Icc p.1 (Function.update p.2 i (min (p.2 i) c)) = Icc p.1 p.2 ∩ {x | x i ≤ c} := by
  ext x
  simp only [mem_Icc,mem_inter_iff,mem_ofPred_eq,le_update_iff,le_min_iff]
  constructor
  · rintro ⟨l,⟨h,hc⟩,k⟩
    refine ⟨⟨l,fun j => ?_⟩,hc⟩
    by_cases e : j = i
    · exact e ▸ h
    · exact k j e
  · rintro ⟨⟨l,h⟩,hc⟩
    exact ⟨l,⟨h i,hc⟩,fun j _ => h j⟩

lemma upperSubset (i : Fin n) (c : ℝ) (S : Family n) :
    body (upper i c S) ⊆ body S ∩ {x | c ≤ x i} := by
  intro x hx
  simp only [body,upper,mem_iUnion,Finset.mem_image,Finset.mem_filter] at hx
  obtain ⟨_,⟨p,⟨hp,_⟩,rfl⟩,hx⟩ := hx
  rw [upperBox] at hx
  exact ⟨mem_biUnion hp hx.1,hx.2⟩

lemma lowerSubset (i : Fin n) (c : ℝ) (S : Family n) :
    body (lower i c S) ⊆ body S ∩ {x | x i ≤ c} := by
  intro x hx
  simp only [body,lower,mem_iUnion,Finset.mem_image,Finset.mem_filter] at hx
  obtain ⟨_,⟨p,⟨hp,_⟩,rfl⟩,hx⟩ := hx
  change x ∈ Icc p.1 (Function.update p.2 i (min (p.2 i) c)) at hx
  rw [lowerBox] at hx
  exact ⟨mem_biUnion hp hx.1,hx.2⟩

/-- A hyperplane has measure zero. -/
lemma plane (i : Fin n) (c : ℝ) : volume {x : Space n | x i = c} = 0 :=
  by rw [volume_pi]; exact Measure.pi_hyperplane (α := fun _ => ℝ) _ i c

lemma upperVolume (i : Fin n) (c : ℝ) (S : Family n) :
    volume.real (body (upper i c S)) = volume.real (body S ∩ {x | c ≤ x i}) := by
  unfold Measure.real
  congr 1
  refine le_antisymm (measure_mono (upperSubset i c S)) ?_
  refine (measure_mono (t := body (upper i c S) ∪ {x | x i = c}) ?_).trans
    ((measure_union_le _ _).trans (by rw [plane,add_zero]))
  rintro x ⟨hx,hc⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
  by_cases h : c < p.2 i
  · refine Or.inl (mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hp,h⟩),?_⟩)
    rw [upperBox]
    exact ⟨hx,hc⟩
  · exact Or.inr (le_antisymm ((hx.2 i).trans (not_lt.mp h)) hc)

lemma lowerVolume (i : Fin n) (c : ℝ) (S : Family n) :
    volume.real (body (lower i c S)) = volume.real (body S ∩ {x | x i ≤ c}) := by
  unfold Measure.real
  congr 1
  refine le_antisymm (measure_mono (lowerSubset i c S)) ?_
  refine (measure_mono (t := body (lower i c S) ∪ {x | x i = c}) ?_).trans
    ((measure_union_le _ _).trans (by rw [plane,add_zero]))
  rintro x ⟨hx,hc⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
  by_cases h : p.1 i < c
  · refine Or.inl (mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨hp,h⟩),?_⟩)
    change x ∈ Icc p.1 (Function.update p.2 i (min (p.2 i) c))
    rw [lowerBox]
    exact ⟨hx,hc⟩
  · exact Or.inr (le_antisymm hc ((not_lt.mp h).trans (hx.1 i)))

/-- Compact sets on different sides of a hyperplane: the volumes add up. -/
lemma sidesAdd {i : Fin n} {c : ℝ} {X Y : Set (Space n)} (cx : IsCompact X) (cy : IsCompact Y)
    (hx : X ⊆ {x | c ≤ x i}) (hy : Y ⊆ {x | x i ≤ c}) :
    volume.real (X ∪ Y) = volume.real X + volume.real Y := by
  refine measureReal_union₀ cy.measurableSet.nullMeasurableSet ?_
    cx.measure_lt_top.ne cy.measure_lt_top.ne
  exact measure_mono_null (fun x h => le_antisymm (hy h.2) (hx h.1)) (plane i c)

lemma cutVolume (i : Fin n) (c : ℝ) (S : Family n) :
    volume.real (body S) = volume.real (body (upper i c S)) + volume.real (body (lower i c S)) := by
  have cu : IsClosed {x : Space n | c ≤ x i} := isClosed_le continuous_const (continuous_apply i)
  have cl : IsClosed {x : Space n | x i ≤ c} := isClosed_le (continuous_apply i) continuous_const
  rw [upperVolume,lowerVolume,← sidesAdd ((compactBody S).inter_right cu)
    ((compactBody S).inter_right cl) inter_subset_right inter_subset_right,← inter_union_distrib_left]
  congr 2
  exact (inter_eq_left.mpr fun x _ => le_total c (x i)).symm

lemma upperGood (i : Fin n) (c : ℝ) {S : Family n} (g : Good S) : Good (upper i c S) := by
  constructor
  · intro p hp j
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp h
    by_cases e : j = i
    · subst e
      simpa using ⟨g.1 p hs j,hc⟩
    · simpa [e] using g.1 p hs j
  · intro p hp q hq ne
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hq
    refine (g.2 p (Finset.mem_filter.mp h).1 q (Finset.mem_filter.mp k).1
      fun e => ne (by rw [e])).mono (interior_mono ?_) (interior_mono ?_)
    all_goals
      rw [upperBox]
      exact inter_subset_left

lemma lowerGood (i : Fin n) (c : ℝ) {S : Family n} (g : Good S) : Good (lower i c S) := by
  constructor
  · intro p hp j
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp h
    by_cases e : j = i
    · subst e
      simpa using ⟨g.1 p hs j,hc⟩
    · simpa [e] using g.1 p hs j
  · intro p hp q hq ne
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hq
    refine (g.2 p (Finset.mem_filter.mp h).1 q (Finset.mem_filter.mp k).1
      fun e => ne (by rw [e])).mono (interior_mono ?_) (interior_mono ?_)
    · exact (lowerBox i c p).le.trans inter_subset_left
    · exact (lowerBox i c q).le.trans inter_subset_left

lemma upperCard (i : Fin n) (c : ℝ) (S : Family n) : (upper i c S).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

lemma lowerCard (i : Fin n) (c : ℝ) (S : Family n) : (lower i c S).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- At least two boxes: some hyperplane has one box on each side, so both parts
are nonempty and consist of fewer boxes. -/
lemma cutting {S : Family n} (g : Good S) (two : 2 ≤ S.card) :
    ∃ i c, (upper i c S).Nonempty ∧ (lower i c S).Nonempty ∧
      (upper i c S).card < S.card ∧ (lower i c S).card < S.card := by
  have main : ∀ p ∈ S, ∀ q ∈ S, ∀ i, p.2 i ≤ q.1 i →
      ∃ i c, (upper i c S).Nonempty ∧ (lower i c S).Nonempty ∧
        (upper i c S).card < S.card ∧ (lower i c S).card < S.card := by
    intro p hp q hq i h
    refine ⟨i,p.2 i,⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hq,h.trans_lt (g.1 q hq i)⟩)⟩,⟨_,Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hp,g.1 p hp i⟩)⟩,?_,?_⟩
    · exact Finset.card_image_le.trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩))
    · exact Finset.card_image_le.trans_lt (Finset.card_lt_card
        (Finset.filter_ssubset.mpr ⟨q,hq,not_lt.mpr h⟩))
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨i,h | h⟩ := separated (g.1 p hp) (g.1 q hq) (g.2 p hp q hq ne)
  · exact main p hp q hq i h
  · exact main q hq p hp i h

/-- The volume above the hyperplane `x i = c` depends continuously on `c`. -/
lemma continuousCut (i : Fin n) {B : Set (Space n)} (cb : IsCompact B) :
    Continuous fun c => volume.real (B ∩ {x | c ≤ x i}) := by
  have ms (c : ℝ) : MeasurableSet {x : Space n | c ≤ x i} :=
    (isClosed_le continuous_const (continuous_apply i)).measurableSet
  have eq (c : ℝ) : volume.real (B ∩ {x | c ≤ x i}) =
      ∫ x in B, {x : Space n | c ≤ x i}.indicator (fun _ => (1:ℝ)) x := by
    rw [integral_indicator (ms c),setIntegral_const,smul_eq_mul,mul_one,
      measureReal_restrict_apply (ms c),inter_comm]
  simp_rw [eq]
  refine continuous_iff_continuousAt.mpr fun c => ?_
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · exact Eventually.of_forall fun d =>
      (measurable_const.indicator (ms d)).aestronglyMeasurable
  · refine Eventually.of_forall fun d => Eventually.of_forall fun x => ?_
    by_cases h : d ≤ x i <;> simp [indicator,h]
  · exact integrableOn_const cb.measure_lt_top.ne
  · have ae : ∀ᵐ x : Space n ∂volume.restrict B, x i ≠ c :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (plane i c))
    filter_upwards [ae] with x hx
    rcases hx.lt_or_gt with h | h
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [lt_mem_nhds h] with d hd
      simp [indicator,not_le.mpr hd]
    · refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with d hd
      simp [indicator,le_of_lt hd]

/-- Every ratio is attained by a hyperplane orthogonal to the given direction.
Moving the hyperplane by `c` is the same as moving the body by `-c`. -/
lemma ratio (i : Fin n) {B : Set (Space n)} (cb : IsCompact B) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∃ c, volume.real (B ∩ {x | c ≤ x i}) = θ * volume.real B := by
  obtain ⟨M,hM⟩ := (cb.image (continuous_apply i)).isBounded.subset_closedBall 0
  have bd (x) (hx : x ∈ B) : |x i| ≤ M := by simpa using hM (mem_image_of_mem _ hx)
  have low : volume.real (B ∩ {x | -M ≤ x i}) = volume.real B := by
    rw [inter_eq_left.mpr fun x hx => (abs_le.mp (bd x hx)).1]
  have high : volume.real (B ∩ {x | M+1 ≤ x i}) = 0 := by
    have : B ∩ {x | M+1 ≤ x i} = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and,not_le]
      exact fun hx => (abs_le.mp (bd x hx)).2.trans_lt (lt_add_one M)
    simp [this]
  have v : 0 ≤ volume.real B := measureReal_nonneg
  exact mem_range_of_exists_le_of_exists_ge (continuousCut i cb)
    ⟨M+1,high.le.trans (mul_nonneg h0 v)⟩ ⟨-M,(mul_le_of_le_one_left v h1).trans low.ge⟩

end Arche.Lessons.LebesgueMeasure.BoxUnions
