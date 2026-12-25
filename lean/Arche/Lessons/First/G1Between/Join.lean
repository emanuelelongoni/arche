import Arche.Lessons.First.G1Between.Hull

set_option autoImplicit false

/-!
Certificate for `geo.between.join.proof`: the hull of the union of two non-empty convex sets is the
union of the segments from one set to the other.
-/

namespace Arche.Lessons.First.G1Between.Join

open Finset
open Arche.Lessons.First.G1Affine.Averages Hull

variable {K V X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddTorsor V X]

/-- Part (a) of `geo.between.hull` for an average over some of the indices. -/
theorem average_mem_finset {C : Set X} (hC : IsConvex K C) {n : ℕ} (s : Finset (Fin n))
    (l : Fin n → K) (P : Fin n → X) (h0 : ∀ i ∈ s, 0 ≤ l i) (h1 : ∑ i ∈ s, l i = 1)
    (hP : ∀ i ∈ s, P i ∈ C) : average s l P ∈ C := by
  rw [average_finset]
  refine hC.average_mem _ _ (fun i => h0 _ (s.orderEmbOfFin_mem rfl i)) ?_
    fun i => hP _ (s.orderEmbOfFin_mem rfl i)
  rw [← h1]
  conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl, sum_map]
  rfl

/-- Step 1: the hull is convex and contains `P` and `Q`. -/
theorem seg_subset_hull {A B : Set X} {P Q : X} (hP : P ∈ A) (hQ : Q ∈ B) :
    seg K P Q ⊆ hull K (A ∪ B) :=
  isConvex_hull (A ∪ B) P (subset_hull _ (Or.inl hP)) Q (subset_hull _ (Or.inr hQ))

/-- Step 2: every point of the hull lies on a segment from `A` to `B`. -/
theorem exists_seg {A B : Set X} (hA : IsConvex K A) (hB : IsConvex K B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) {R : X} (hR : R ∈ hull K (A ∪ B)) :
    ∃ P ∈ A, ∃ Q ∈ B, R ∈ seg K P Q := by
  classical
  obtain ⟨n, l, S, h0, h1, hS, rfl⟩ := hR
  -- `I` holds the indices of points of `A`, and `J` the others, whose points lie in `B`
  let I : Finset (Fin n) := univ.filter fun i => S i ∈ A
  let J : Finset (Fin n) := univ.filter fun i => S i ∉ A
  have hI : ∀ i ∈ I, S i ∈ A := fun i hi => (mem_filter.1 hi).2
  have hJ : ∀ i ∈ J, S i ∈ B := fun i hi => (hS i).resolve_left (mem_filter.1 hi).2
  have hcov : ∀ i, i ∈ I ∨ i ∈ J := fun i => by simp [I, J, em]
  have hdis : Disjoint I J := disjoint_filter_filter_not _ _ _
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ I, l i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ i ∈ J, l i := ⟨_, rfl⟩
  have hst : s + t = 1 := by
    rw [hs, ht, ← h1]
    exact sum_filter_add_sum_filter_not univ _ _
  have hs0 : 0 ≤ s := hs ▸ sum_nonneg fun i _ => h0 i
  have ht0 : 0 ≤ t := ht ▸ sum_nonneg fun i _ => h0 i
  by_cases ht' : t = 0
  · -- all weights at points of `B` are 0, so `R` is an average of points of `A`
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 (ht.symm.trans ht')
    obtain ⟨Q, hQ⟩ := hB0
    refine ⟨average univ l S, ?_, Q, hQ, left_mem_seg _ _⟩
    rw [average_subset (subset_univ I) l S fun i _ hi => h2 i ((hcov i).resolve_left hi)]
    exact average_mem_finset hA I l S (fun i _ => h0 i) (by rw [← hs, ← hst, ht', add_zero]) hI
  by_cases hs' : s = 0
  · -- in the same way `R` is an average of points of `B`
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 (hs.symm.trans hs')
    obtain ⟨P, hP⟩ := hA0
    refine ⟨P, hP, average univ l S, ?_, right_mem_seg _ _⟩
    rw [average_subset (subset_univ J) l S fun i _ hi => h2 i ((hcov i).resolve_right hi)]
    exact average_mem_finset hB J l S (fun i _ => h0 i) (by rw [← ht, ← hst, hs', zero_add]) hJ
  · -- average the points of each set first
    obtain ⟨_, hI1, hJ1, hgr⟩ := grouping_two S l h1 hdis hcov hs ht hs' ht'
    refine ⟨average I (fun i => l i / s) S, ?_, average J (fun i => l i / t) S, ?_, ?_⟩
    · exact average_mem_finset hA I _ S (fun i _ => div_nonneg (h0 i) hs0) hI1 hI
    · exact average_mem_finset hB J _ S (fun i _ => div_nonneg (h0 i) ht0) hJ1 hJ
    · rw [hgr]
      exact average_mem_seg hs0 ht0 hst _ _

/-- The first claim: `conv(A ∪ B)` is the union of the segments `[P, Q]` with `P ∈ A`, `Q ∈ B`. -/
theorem hull_union {A B : Set X} (hA : IsConvex K A) (hB : IsConvex K B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) : hull K (A ∪ B) = ⋃ P ∈ A, ⋃ Q ∈ B, seg K P Q := by
  ext R
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨exists_seg hA hB hA0 hB0, fun ⟨_, hP, _, hQ, hR⟩ => seg_subset_hull hP hQ hR⟩

variable (K X) in
/-- Certifies `geo.between.join.proof`: the claim for two convex sets, and the special case of a
convex set and a point. -/
theorem certificate :
    (∀ A B : Set X, IsConvex K A → IsConvex K B → A.Nonempty → B.Nonempty →
      hull K (A ∪ B) = ⋃ P ∈ A, ⋃ Q ∈ B, seg K P Q) ∧
    ∀ (C : Set X) (P : X), IsConvex K C → C.Nonempty →
      hull K (C ∪ {P}) = ⋃ Q ∈ C, seg K P Q := by
  refine ⟨fun A B => hull_union, fun C P hC hC0 => ?_⟩
  -- a single point is a convex set
  rw [Set.union_comm, hull_union (isConvex_singleton P) hC (Set.singleton_nonempty P) hC0]
  simp

end Arche.Lessons.First.G1Between.Join
