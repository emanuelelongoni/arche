import Mathlib
open Set MeasureTheory
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Prices
noncomputable section

def intervals (s : Set ℚ) : Prop :=
  ∃ t : Finset (ℚ × ℚ), s = ⋃ p ∈ t, Ico p.1 p.2

private def Good (u : Set ℝ) : Prop :=
  MeasurableSet u ∧ ∀ x : ℝ, ∃ y > x, ∀ z ∈ Ico x y, z ∈ u ↔ x ∈ u

private lemma basic (a b : ℝ) : Good (Ico a b) := by
  refine ⟨measurableSet_Ico, fun x => ?_⟩
  by_cases h : x < a
  · exact ⟨a, h, fun z hz => iff_of_false (fun p => hz.2.not_ge p.1) (fun p => h.not_ge p.1)⟩
  by_cases k : x < b
  · exact ⟨b, k, fun z hz => iff_of_true ⟨(le_of_not_gt h).trans hz.1, hz.2⟩ ⟨le_of_not_gt h, k⟩⟩
  exact ⟨x+1, by linarith, fun z hz => iff_of_false
    (fun p => k (hz.1.trans_lt p.2)) (fun p => k p.2)⟩

private lemma unions {ι : Type} (t : Finset ι) (u : ι → Set ℝ) (h : ∀ i ∈ t, Good (u i)) :
    Good (⋃ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ⟨MeasurableSet.empty, fun x => ⟨x+1, by linarith, fun _ _ => Iff.rfl⟩⟩
  | @insert i t _ ih =>
    have a := h i (by simp)
    have b := ih fun j hj => h j (by simp [hj])
    rw [Finset.set_biUnion_insert]
    refine ⟨a.1.union b.1, fun x => ?_⟩
    obtain ⟨y, hy, hy'⟩ := a.2 x
    obtain ⟨w, hw, hw'⟩ := b.2 x
    refine ⟨min y w, lt_min hy hw, fun z hz => ?_⟩
    exact or_congr (hy' z ⟨hz.1, (lt_min_iff.mp hz.2).1⟩) (hw' z ⟨hz.1, (lt_min_iff.mp hz.2).2⟩)

private def extend (s : Set ℚ) : Set ℝ :=
  {x | ∃ y > x, ∀ q : ℚ, (q:ℝ) ∈ Ico x y → q ∈ s}

private lemma recovers {u : Set ℝ} (hu : Good u) :
    extend ((fun q : ℚ => (q : ℝ)) ⁻¹' u) = u := by
  ext x
  obtain ⟨y, hy, hh⟩ := hu.2 x
  constructor
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hy hz)
    exact (hh q ⟨hq.le, (lt_min_iff.mp hq').1⟩).mp (hz' q ⟨hq.le, (lt_min_iff.mp hq').2⟩)
  · exact fun hx => ⟨y, hy, fun q hq => (hh q hq).mpr hx⟩

private lemma model {s : Set ℚ} (hs : intervals s) :
    Good (extend s) ∧ (fun q : ℚ => (q : ℝ)) ⁻¹' extend s = s := by
  obtain ⟨t, rfl⟩ := hs
  have hu := unions t (fun p => Ico (p.1 : ℝ) (p.2 : ℝ)) (fun _ _ => basic _ _)
  have eq : (fun q : ℚ => (q : ℝ)) ⁻¹' (⋃ p ∈ t, Ico (p.1 : ℝ) (p.2 : ℝ)) =
      ⋃ p ∈ t, Ico p.1 p.2 := by ext; simp
  rw [← eq, recovers hu]
  exact ⟨hu, rfl⟩

def price (s : Set ℚ) := volume (extend s)

theorem certificate :
    (∀ s : Set ℚ, MeasurableSet s) ∧
    (∀ s, intervals s → price s < ∞) ∧
    (¬ ∃ μ : Measure ℚ, ∀ a b : ℚ, a < b → μ (Ico a b) = ENNReal.ofReal ((b:ℝ) - a)) ∧
    (∀ a b : ℚ, a < b → price (Ico a b) = ENNReal.ofReal ((b:ℝ) - a)) ∧
    (∀ {ι : Type} (t : Finset ι) (s : ι → Set ℚ), (∀ i ∈ t, intervals (s i)) →
      (t : Set ι).PairwiseDisjoint s → price (⋃ i ∈ t, s i) = ∑ i ∈ t, price (s i)) := by
  refine ⟨fun s => (Set.to_countable s).measurableSet, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨t, rfl⟩
    have hu := unions t (fun p => Ico (p.1 : ℝ) (p.2 : ℝ)) (fun _ _ => basic _ _)
    have eq : (fun q : ℚ => (q : ℝ)) ⁻¹' (⋃ p ∈ t, Ico (p.1 : ℝ) (p.2 : ℝ)) =
        ⋃ p ∈ t, Ico p.1 p.2 := by ext; simp
    rw [price, ← eq, recovers hu]
    exact (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun p _ => by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
  · rintro ⟨μ, h⟩
    have hs (q : ℚ) : μ {q} = 0 := by
      apply le_antisymm _ bot_le
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn
        (show (q : ℝ) < q + (ε : ℝ) by exact lt_add_of_pos_right _ (by exact_mod_cast hε))
      have hqb : q < b := by exact_mod_cast hb
      refine (measure_mono (singleton_subset_iff.mpr (show q ∈ Ico q b from ⟨le_rfl, hqb⟩))).trans ?_
      rw [h q b hqb, bot_eq_zero, zero_add, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hz := measure_iUnion_null hs
    simp only [iUnion_of_singleton] at hz
    have := measure_mono_null (subset_univ (Ico 0 1)) hz
    simp [h 0 1 zero_lt_one] at this
  · intro a b _
    have he : Ico a b = (fun q : ℚ => (q : ℝ)) ⁻¹' Ico (a : ℝ) (b : ℝ) := by ext; simp
    rw [price, he, recovers (basic _ _), Real.volume_Ico]
  · intro ι t s h hd
    have hg := unions t (fun i => extend (s i)) (fun i hi => (model (h i hi)).1)
    have he : (fun q : ℚ => (q : ℝ)) ⁻¹' (⋃ i ∈ t, extend (s i)) = ⋃ i ∈ t, s i := by
      simp only [preimage_iUnion]
      exact iUnion_congr fun i => iUnion_congr fun hi => (model (h i hi)).2
    unfold price
    rw [← he, recovers hg]
    refine measure_biUnion_finset ?_ (fun i hi => (model (h i hi)).1.1)
    rw [pairwiseDisjoint_iff]
    rintro i hi j hj ⟨x, ⟨y, hy, hy'⟩, z, hz, hz'⟩
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min hy hz)
    exact pairwiseDisjoint_iff.mp hd hi hj ⟨q, hy' q ⟨hq.le, (lt_min_iff.mp hq').1⟩,
      hz' q ⟨hq.le, (lt_min_iff.mp hq').2⟩⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes1.Prices
