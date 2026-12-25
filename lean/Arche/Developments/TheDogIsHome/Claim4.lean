import Arche.Lessons.First.G1Between.Join

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.between.hull.the-dog-is-home`, the pause on the three
trees in the section "Between many".

Segments and hulls are those of `Arche.Lessons.First.G1Between.Hull`: `seg K P Q` is the segment,
and `hull K S` the set of all averages of points of `S` with weights at least 0.
An affine space with the direction `V` is Mathlib's `AddTorsor V X`.
-/

namespace Arche.Developments.TheDogIsHome.Claim4

open Arche.Lessons.First.G1Between.Hull Arche.Lessons.First.G1Between.Join

/-- What the dog reaches in at most `k` runs: `R_0 = S`, and `R_(k+1)` is the union of all segments
between points of `R_k`. -/
def reach (K : Type*) {V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
    [AddTorsor V X] (S : Set X) : ℕ → Set X
  | 0 => S
  | k + 1 => ⋃ P ∈ reach K S k, ⋃ Q ∈ reach K S k, seg K P Q

variable {K V X : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [AddTorsor V X]

theorem mem_reach_succ {S : Set X} {k : ℕ} {R : X} :
    R ∈ reach K S (k + 1) ↔ ∃ P ∈ reach K S k, ∃ Q ∈ reach K S k, R ∈ seg K P Q := by
  simp only [reach, Set.mem_iUnion, exists_prop]

variable [IsStrictOrderedRing K]

/-- Nothing is lost from one step to the next. -/
theorem reach_mono (S : Set X) : Monotone (reach K S) :=
  monotone_nat_of_le_succ fun _ P hP => mem_reach_succ.2 ⟨P, hP, P, hP, left_mem_seg P P⟩

/-- The dog never gets out of the hull, because the hull is convex. -/
theorem reach_subset_hull (S : Set X) (k : ℕ) : reach K S k ⊆ hull K S := by
  induction k with
  | zero => exact subset_hull S
  | succ k ih =>
    intro R hR
    obtain ⟨P, hP, Q, hQ, h⟩ := mem_reach_succ.1 hR
    exact isConvex_hull S P (ih hP) Q (ih hQ) h

/-- `R_1` consists of the three sides. -/
theorem reach_one (A B C : X) :
    reach K {A, B, C} 1 = seg K A B ∪ seg K B C ∪ seg K C A := by
  have hA : A ∈ reach K {A, B, C} 0 := Or.inl rfl
  have hB : B ∈ reach K {A, B, C} 0 := Or.inr (Or.inl rfl)
  have hC : C ∈ reach K {A, B, C} 0 := Or.inr (Or.inr rfl)
  ext R
  constructor
  · intro hR
    obtain ⟨P, hP, Q, hQ, h⟩ := mem_reach_succ.1 hR
    clear hR hA hB hC
    -- a run from a point to itself stays there
    have self : ∀ {P Q : X}, R ∈ seg K P P → R ∈ seg K P Q := fun {P Q} h => by
      rw [Set.mem_singleton_iff.1 (seg_self_subset P h)]
      exact left_mem_seg P Q
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
    · exact Or.inl (Or.inl (self h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (by rwa [seg_comm])
    · exact Or.inl (Or.inl (by rwa [seg_comm]))
    · exact Or.inl (Or.inr (self h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (by rwa [seg_comm]))
    · exact Or.inr (self h)
  · rintro ((h | h) | h)
    · exact mem_reach_succ.2 ⟨A, hA, B, hB, h⟩
    · exact mem_reach_succ.2 ⟨B, hB, C, hC, h⟩
    · exact mem_reach_succ.2 ⟨C, hC, A, hA, h⟩

/-- Every point of the hull is between `A` and a point `M` of the opposite side. -/
theorem exists_opposite {A B C R : X} (hR : R ∈ hull K {A, B, C}) :
    ∃ M ∈ seg K B C, R ∈ seg K A M := by
  have hBC : IsConvex K (seg K B C) := by
    -- the segment is the hull of its ends
    have h : seg K B C = hull K ({B} ∪ {C}) := by
      rw [hull_union (isConvex_singleton B) (isConvex_singleton C) ⟨B, rfl⟩ ⟨C, rfl⟩]
      simp
    rw [h]
    exact isConvex_hull _
  have hsub : ({A, B, C} : Set X) ⊆ hull K ({A} ∪ seg K B C) := by
    rintro P (rfl | rfl | rfl)
    · exact subset_hull _ (Or.inl rfl)
    · exact subset_hull _ (Or.inr (left_mem_seg _ _))
    · exact subset_hull _ (Or.inr (right_mem_seg _ _))
  obtain ⟨_, rfl, M, hM, h⟩ := exists_seg (isConvex_singleton A) hBC ⟨A, rfl⟩
    ⟨B, left_mem_seg _ _⟩ (hull_subset (isConvex_hull _) hsub hR)
  exact ⟨M, hM, h⟩

theorem reach_two (A B C : X) : reach K {A, B, C} 2 = hull K {A, B, C} := by
  refine (reach_subset_hull _ 2).antisymm fun R hR => ?_
  obtain ⟨M, hM, h⟩ := exists_opposite hR
  refine mem_reach_succ.2 ⟨A, ?_, M, ?_, h⟩
  · exact reach_mono _ zero_le_one (Or.inl rfl)
  · rw [reach_one]
    exact Or.inl (Or.inr hM)

variable (K) in
/-- The claim `m4`. It holds for any three points of any affine space over an ordered field, so in
particular for three points of a plane that are not on one line. -/
theorem certificate (A B C : X) :
    -- `R_0` consists of the three points, and `R_(k+1)` of all segments between points of `R_k`
    (reach K {A, B, C} 0 = {A, B, C} ∧ ∀ k, reach K {A, B, C} (k + 1) =
      ⋃ P ∈ reach K {A, B, C} k, ⋃ Q ∈ reach K {A, B, C} k, seg K P Q) ∧
    -- `R_1` is the union of the three sides
    reach K {A, B, C} 1 = seg K A B ∪ seg K B C ∪ seg K C A ∧
    -- `R_2` is the hull
    reach K {A, B, C} 2 = hull K {A, B, C} ∧
    -- and after that nothing new comes
    (∀ k, 2 ≤ k → reach K {A, B, C} k = reach K {A, B, C} 2) ∧
    -- the reason of the page: each point of the hull is between `A` and a point `M` of `[B, C]`
    ∀ R ∈ hull K {A, B, C}, ∃ M ∈ seg K B C, R ∈ seg K A M := by
  refine ⟨⟨rfl, fun _ => rfl⟩, reach_one A B C, reach_two A B C, fun k hk => ?_,
    fun _ => exists_opposite⟩
  refine Set.Subset.antisymm ?_ (reach_mono _ hk)
  rw [reach_two]
  exact reach_subset_hull _ k

end Arche.Developments.TheDogIsHome.Claim4
