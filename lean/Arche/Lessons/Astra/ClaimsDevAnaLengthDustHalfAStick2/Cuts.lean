import Arche.Lessons.InfiniteSets.Vitali

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Cuts

open MeasureTheory Set Arche.Lessons.InfiniteSets.Vitali
open scoped ENNReal

noncomputable abbrev outer := (volume : Measure ℝ).toOuterMeasure

/-- The cut test is imposed for every test set, including non-Borel ones. -/
abbrev CutsWell (A : Set ℝ) : Prop := outer.IsCaratheodory A

/-- If every set passed the test, Lebesgue outer length would be a
translation-invariant countably additive length on the whole power set.
The rational transversal argument rules this out. -/
lemma fails_cut : ∃ V : Set ℝ, ¬ CutsWell V := by
  by_contra! h
  apply vitali
  refine ⟨volume, ?_, ?_, ?_⟩
  · simp [Real.volume_Ico]
  · intro A t
    rw [shift, image_add_right, measure_preimage_add_right]
  · intro f hd
    exact outer.f_iUnion (fun i => h (f i)) hd

lemma infinitely_many (A : ℕ → Set ℝ) (h : ∀ i, CutsWell (A i)) :
    CutsWell {x | {i | x ∈ A i}.Infinite} := by
  have eq : {x | {i | x ∈ A i}.Infinite} = ⋂ n, ⋃ j, A (n+j) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hi n
      obtain ⟨m,hx,hm⟩ := hi.exists_gt n
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm.le
      exact ⟨j,hx⟩
    · intro hh hf
      obtain ⟨b,hb⟩ := hf.bddAbove
      obtain ⟨j,hj⟩ := hh (b+1)
      have := hb (show b+1+j ∈ {i | x ∈ A i} from hj)
      omega
  rw [eq]
  apply outer.isCaratheodory_compl_iff.mp
  rw [compl_iInter]
  exact outer.isCaratheodory_iUnion fun n => outer.isCaratheodory_compl
    (outer.isCaratheodory_iUnion fun j => h (n+j))

/-- Options 1, 2 and 4 hold. The counterexamples to 3 and 5 are respectively
the unit interval repeated twice and the singleton decomposition of a bad cut. -/
theorem which_sets_cut_well :
    (∀ A B, CutsWell A → CutsWell B → CutsWell (A ∩ B)) ∧
    (∀ A : Set ℝ, volume A = 0 → CutsWell Aᶜ) ∧
    (∃ A B, CutsWell A ∧ CutsWell B ∧ volume (A ∪ B) ≠ volume A + volume B) ∧
    (∀ A : ℕ → Set ℝ, (∀ i, CutsWell (A i)) → CutsWell {x | {i | x ∈ A i}.Infinite}) ∧
    (∃ V : Set ℝ, (∀ x ∈ V, CutsWell {x}) ∧ ¬ CutsWell (⋃ x ∈ V, {x})) := by
  refine ⟨fun _ _ => outer.isCaratheodory_inter,
    fun _ h => outer.isCaratheodory_compl (outer.isCaratheodory_of_measure_eq_zero h),
    ?_, infinitely_many, ?_⟩
  · have good : CutsWell (Icc 0 1) :=
      le_toOuterMeasure_caratheodory volume _ measurableSet_Icc
    refine ⟨_, _, good, good, ?_⟩
    norm_num [Real.volume_Icc]
  · obtain ⟨V,hV⟩ := fails_cut
    exact ⟨V, fun x _ => outer.isCaratheodory_of_measure_eq_zero (measure_singleton x),
      by simpa using hV⟩

end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Cuts
