import Mathlib

open MeasureTheory Set Function
open scoped ENNReal
namespace Arche.Lessons.LebesgueMeasure.Caratheodory

variable {X : Type*} (μ : OuterMeasure X)

private lemma complement {a : Set X} (ha : μ.IsCaratheodory a) :
    μ.IsCaratheodory aᶜ := by
  intro t
  simpa [sdiff_eq, add_comm] using ha t

private lemma joinCut {a b : Set X} (ha : μ.IsCaratheodory a)
    (hb : μ.IsCaratheodory b) : μ.IsCaratheodory (a ∪ b) := by
  apply (μ.isCaratheodory_iff_le').2
  intro t
  have e : t ∩ (a ∪ b) = t ∩ a ∪ (t \ a) ∩ b := by grind
  have d : t \ (a ∪ b) = (t \ a) \ b := by grind
  rw [e, d, ha t, hb (t \ a), ← add_assoc]
  exact add_le_add (measure_union_le _ _) le_rfl

variable {a : ℕ → Set X} (h : ∀ i, μ.IsCaratheodory (a i))
    (hd : Pairwise (Disjoint on a))

include h in
private lemma prefixCut (n : ℕ) : μ.IsCaratheodory (⋃ i < n, a i) := by
  induction n with
  | zero => simp [OuterMeasure.IsCaratheodory]
  | succ n ih =>
    rw [biUnion_lt_succ]
    exact joinCut μ ih (h n)

include h hd in
private lemma split (t : Set X) :
    μ t = (∑' i, μ (t ∩ a i)) + μ (t \ ⋃ i, a i) := by
  have fin (n : ℕ) : μ (t ∩ ⋃ i < n, a i) = ∑ i ∈ Finset.range n, μ (t ∩ a i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have dis : Disjoint (⋃ i < n, a i) (a n) :=
        disjoint_iUnion_left.2 fun i => disjoint_iUnion_left.2 fun hi => hd (ne_of_lt hi)
      rw [biUnion_lt_succ, Finset.sum_range_succ, ← ih, h n (t ∩ _), add_comm]
      rw [Set.disjoint_left] at dis
      congr 2 <;> grind
  apply le_antisymm
  · have sub := measure_iUnion_le (μ := μ) fun i => t ∩ a i
    rw [← inter_iUnion] at sub
    exact (measure_le_inter_add_sdiff μ t (⋃ i, a i)).trans (add_le_add sub le_rfl)
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
  refine iSup_le fun n => ?_
  rw [← fin, prefixCut μ h n t]
  exact add_le_add le_rfl (measure_mono (sdiff_subset_sdiff_right
    (iUnion₂_subset fun i _ => subset_iUnion a i)))

include h hd in
private lemma disjointCut : μ.IsCaratheodory (⋃ i, a i) := by
  apply (μ.isCaratheodory_iff_le').2
  intro t
  rw [split μ h hd t, inter_iUnion]
  exact add_le_add (measure_iUnion_le _) le_rfl

/-- ana.lebesgue.caratheodory.proof. The cuts form a sigma algebra with
countably additive restriction and contain every outer-null set. -/
theorem cuts :
    μ.IsCaratheodory univ ∧ μ ∅ = 0 ∧
    (∀ a, μ.IsCaratheodory a → μ.IsCaratheodory aᶜ) ∧
    (∀ a : ℕ → Set X, (∀ i, μ.IsCaratheodory (a i)) → μ.IsCaratheodory (⋃ i, a i)) ∧
    (∀ a : ℕ → Set X, (∀ i, μ.IsCaratheodory (a i)) → Pairwise (Disjoint on a) →
      μ (⋃ i, a i) = ∑' i, μ (a i)) ∧
    (∀ a, μ a = 0 → μ.IsCaratheodory a) := by
  have empty : μ.IsCaratheodory ∅ := by simp [OuterMeasure.IsCaratheodory]
  have countAdd (s : ℕ → Set X) (hs : ∀ i, μ.IsCaratheodory (s i))
      (ds : Pairwise (Disjoint on s)) : μ (⋃ i, s i) = ∑' i, μ (s i) := by
    simpa [inter_eq_self_of_subset_right (subset_iUnion s _)] using split μ hs ds (⋃ i, s i)
  refine ⟨by simpa using complement μ empty, measure_empty, fun _ => complement μ,
    ?_, countAdd, ?_⟩
  · intro s hs
    have pieces (i : ℕ) : μ.IsCaratheodory (disjointed s i) := by
      refine disjointedRec (fun _ j ht => ?_) (hs i)
      simpa [sdiff_eq] using complement μ (joinCut μ (complement μ ht) (hs j))
    rw [← iUnion_disjointed]
    exact disjointCut μ pieces (disjoint_disjointed _)
  · intro s z
    apply (μ.isCaratheodory_iff_le').2
    intro t
    rw [measure_mono_null inter_subset_right z, zero_add]
    exact measure_mono sdiff_subset

end Arche.Lessons.LebesgueMeasure.Caratheodory
