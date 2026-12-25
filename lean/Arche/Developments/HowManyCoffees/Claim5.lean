import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit false

namespace Arche.Developments.HowManyCoffees.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.closure.adjoint-exists.how-many-coffees`, stated in the problem
"If, then with open sets".
-/

/-- The union of all open `C` with `C ∩ A ⊆ B`. -/
def ifThen {X : Type*} [TopologicalSpace X] (A B : Set X) : Set X := ⋃₀ {C | IsOpen C ∧ C ∩ A ⊆ B}

/-- "Not `A`": the case `B = ∅`. That this is the largest open set disjoint from `A` is part of the
certificate. -/
def neg {X : Type*} [TopologicalSpace X] (A : Set X) : Set X := ifThen A ∅

section
variable {X : Type*} [TopologicalSpace X]

theorem ifThen_greatest (A B : Set X) : IsGreatest {C | IsOpen C ∧ C ∩ A ⊆ B} (ifThen A B) := by
  refine ⟨⟨isOpen_sUnion fun C hC => hC.1, ?_⟩, fun C hC => Set.subset_sUnion_of_mem hC⟩
  rintro x ⟨⟨C, hC, hx⟩, hA⟩
  exact hC.2 ⟨hx, hA⟩

theorem neg_greatest (A : Set X) : IsGreatest {C | IsOpen C ∧ Disjoint C A} (neg A) := by
  simp only [Set.disjoint_iff]
  exact ifThen_greatest A ∅

end

/-- The claim `m5`. "Not `A`" is formed for open sets `A`, as in the reading. -/
theorem certificate :
    (∀ (X : Type*) [TopologicalSpace X] (A B : Set X), IsOpen A → IsOpen B →
      -- the union `D` of all open `C` with `C ∩ A ⊆ B` satisfies `D ∩ A ⊆ B`
      ifThen A B ∩ A ⊆ B ∧
      -- so it is the largest such open set
      IsGreatest {C | IsOpen C ∧ C ∩ A ⊆ B} (ifThen A B) ∧
      -- not `A` is the largest open set disjoint from `A`
      IsGreatest {C | IsOpen C ∧ Disjoint C A} (neg A) ∧
      -- `A` is a subset of not not `A`
      A ⊆ neg (neg A)) ∧
    -- on the real line, for the open set `A = ℝ \ {0}`: not `A` is empty, and not not `A` is `ℝ`
    (IsOpen (Set.univ \ {0} : Set ℝ) ∧ neg (Set.univ \ {0} : Set ℝ) = ∅ ∧
      neg (neg (Set.univ \ {0} : Set ℝ)) = Set.univ) := by
  have hempty : neg (Set.univ \ {0} : Set ℝ) = ∅ := by
    obtain ⟨ho, hd⟩ := (neg_greatest (Set.univ \ {0} : Set ℝ)).1
    have hsub : neg (Set.univ \ {0} : Set ℝ) ⊆ {0} := fun x hx => by
      by_contra h
      exact Set.disjoint_left.1 hd hx ⟨trivial, h⟩
    rcases Set.subset_singleton_iff_eq.1 hsub with h | h
    · exact h
    · rw [h] at ho
      exact absurd ho (not_isOpen_singleton 0)
  refine ⟨fun X _ A B hA _ => ⟨(ifThen_greatest A B).1.2, ifThen_greatest A B, neg_greatest A,
    (neg_greatest (neg A)).2 ⟨hA, (neg_greatest A).1.2.symm⟩⟩, ?_, hempty, ?_⟩
  · exact isOpen_univ.sdiff isClosed_singleton
  · rw [hempty]
    exact Set.univ_subset_iff.1 ((neg_greatest (∅ : Set ℝ)).2 ⟨isOpen_univ, Set.disjoint_empty _⟩)

end Arche.Developments.HowManyCoffees.Claim5
