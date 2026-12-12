import Mathlib

namespace Arche.Lessons.Cosets.Statements.MaximalAbelianSelfCentralising

open Subgroup

variable {G : Type*} [Group G]

private def maximalAbelian (A : Subgroup G) : Prop :=
  IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → A ≤ B → B = A

/-- Source: grp.cosets.maximal-abelian-self-centralising. -/
theorem maximalAbelianSelfCentralising (A : Subgroup G) :
    (IsMulCommutative A ↔ A ≤ centralizer (A : Set G)) ∧
      (maximalAbelian A ↔ centralizer (A : Set G) = A) ∧
      (maximalAbelian A → center G ≤ A) := by
  have abelian := (le_centralizer_iff_isMulCommutative (K := A)).symm
  have criterion : maximalAbelian A ↔ centralizer (A : Set G) = A := by
    constructor
    · rintro ⟨comm, maximal⟩
      have incl := abelian.mp comm
      apply le_antisymm _ incl
      intro y hy
      let S : Set G := (A : Set G) ∪ {y}
      have commS : ∀ a ∈ S, ∀ b ∈ S, Commute a b := by
        intro a ha b hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact mem_centralizer_iff.mp (incl hb) a ha
        · rw [Set.mem_singleton_iff.mp hb]
          exact mem_centralizer_iff.mp hy a ha
        · rw [Set.mem_singleton_iff.mp ha]
          exact (mem_centralizer_iff.mp hy b hb).symm
        · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      have pairwise : S.Pairwise Commute := by
        intro a ha b hb _
        exact commS a ha b hb
      have eq := maximal (closure S) (isMulCommutative_closure pairwise)
        (fun _ hx => subset_closure (Or.inl hx))
      exact eq ▸ subset_closure (Or.inr (Set.mem_singleton y))
    · intro eq
      refine ⟨abelian.mpr (eq.symm ▸ le_rfl), fun B comm incl => le_antisymm ?_ incl⟩
      let _ := comm
      exact eq ▸ (le_centralizer B).trans (centralizer_le incl)
  exact ⟨abelian, criterion, fun h => criterion.mp h ▸ center_le_centralizer (A : Set G)⟩

end Arche.Lessons.Cosets.Statements.MaximalAbelianSelfCentralising
