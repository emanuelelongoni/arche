import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups

namespace Arche.Lessons.Cosets.Statements.NormalSubgroupEquivalences

open Arche.Lessons.Cosets.NormalSubgroups (normalityConjugation normalityImage normalityClass normalityConjugationOne normalityConjugationProduct normalityImageOne normalityImageProduct conjugationInclusionsGiveEquality movePastNormalBySolving normalityTwoToOne normalityOneToThree pointThroughLeftCoset pointThroughRightCoset normalityFourLeftToThree normalityFourRightToThree normalityThreeToTwo normalityTwoToSix normalitySixToTwo normalityThreeCosetProduct normalitySevenToTwo normalityByCycleOfImplications)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.normal-subgroup-equivalences. -/
theorem normalSubgroupEquivalences (H : Subgroup G) :
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) = H) ∧
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) ⊆ H) ∧
    (H.Normal ↔ ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) ∧
    (H.Normal ↔ ∀ x ∈ H, normalityClass x ⊆ H) ∧
    (H.Normal ↔ ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) ∧
    (H.Normal ↔ ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) ∧
    (H.Normal → ∀ a b : G, (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G)) := by
  obtain ⟨eq, sameCosets, left, right, classes, swap, product⟩ := normalityByCycleOfImplications H
  refine ⟨eq, ?_, sameCosets, left, right, classes, swap, product,
    fun hn => normalityThreeCosetProduct H (sameCosets.mp hn)⟩
  exact ⟨fun hn g => (eq.mp hn g).le, fun h =>
    ⟨fun x hx g => h g ⟨x, hx, rfl⟩⟩⟩

end Arche.Lessons.Cosets.Statements.NormalSubgroupEquivalences
