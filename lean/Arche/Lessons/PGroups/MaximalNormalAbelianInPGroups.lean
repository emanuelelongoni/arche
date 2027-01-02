import Arche.Lessons.Nilpotent.MaximalAbelianNormal
import Mathlib.Tactic

/-!
# A maximal normal abelian subgroup of a finite `p`-group is its own centraliser

The enlargement of `A` by an element that is central modulo `A` is made in
`Arche.Lessons.Nilpotent.MaximalAbelianNormal.centralizer_eq`.
-/

namespace Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups

open Subgroup Arche.Lessons.Nilpotent.MaximalAbelianNormal

variable {G : Type*} [Group G]

/-- An abelian subgroup that contains `A` lies in the centraliser of `A`. -/
theorem le_centralizer {A B : Subgroup G} (hB : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) (h : A ≤ B) :
    B ≤ centralizer (A : Set G) :=
  fun b hb => mem_centralizer_iff.2 fun a ha => hB a (h ha) b hb

/-- The converse, in every group. -/
theorem maximal_of_centralizer_eq {A : Subgroup G} [AN : A.Normal]
    (h : centralizer (A : Set G) = A) :
    (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ IsMaximalAbelianNormal A := by
  have ab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
    mem_centralizer_iff.1 (h.ge hy) x hx
  exact ⟨ab, ⟨AN, ab⟩, fun B hB le => (le_centralizer hB.2 le).trans h.le⟩

/-- Certificate for
`grp.pgroups.maximal-normal-abelian-self-centralising.proof-enlarge-by-a-central-element-of-the-quotient`.
`IsMaximalAbelianNormal A` says that `A` is normal and abelian and that no normal abelian subgroup
contains it strictly. -/
theorem enlarge_by_a_central_element :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G], IsPGroup p G →
      (∃ A : Subgroup G, IsMaximalAbelianNormal A) ∧
      ∀ A : Subgroup G, IsMaximalAbelianNormal A →
        centralizer (A : Set G) = A ∧
        (∃ _ : A.Normal, ∃ K : Subgroup (MulAut A), Nonempty (G ⧸ A ≃* K)) ∧
        ∀ B : Subgroup G, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) → ¬ A < B) ∧
    ∀ (G : Type*) [Group G] (A : Subgroup G), A.Normal → centralizer (A : Set G) = A →
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ IsMaximalAbelianNormal A := by
  refine ⟨fun p _ G _ _ hG => ⟨exists_isMaximalAbelianNormal G, fun A hA => ?_⟩,
    fun G _ A AN h => maximal_of_centralizer_eq h⟩
  have := hG.isNilpotent
  have AN : A.Normal := hA.prop.1
  have self := centralizer_eq hA
  exact ⟨self, ⟨AN, (MulAut.conjNormal : G →* MulAut A).range,
    ⟨(QuotientGroup.quotientMulEquivOfEq ((ker_conjNormal A).trans self).symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩⟩,
    fun B hB lt => lt.not_ge ((le_centralizer hB lt.le).trans self.le)⟩

end Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups
