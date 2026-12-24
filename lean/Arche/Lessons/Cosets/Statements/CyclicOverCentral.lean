import Mathlib
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Cosets.Statements.CyclicOverCentral

open Arche.Lessons.Cosets.QuotientByCentre (subgroupOfCentreNormalByConjugation elementIsGeneratorPowerTimesKernel cyclicOverCentralByPowerProducts powersTimesCentre quotientOfCentreGeneratedByOneElement)

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.cyclic-over-central. -/
theorem cyclicOverCentral (N : Subgroup G) (central : N ≤ center G) :
    ∃ normal : N.Normal,
      let := normal
      (IsCyclic (G ⧸ N) → ∀ x y : G, x * y = y * x) ∧
      ((∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) ↔ IsCyclic (G ⧸ center G)) ∧
      ((∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) → ∀ x y : G, x * y = y * x) := by
  let normal := subgroupOfCentreNormalByConjugation N central
  let := normal
  have abelian (H : Subgroup G) [H.Normal] (hH : H ≤ center G)
      (cyclic : IsCyclic (G ⧸ H)) : ∀ x y : G, x * y = y * x := by
    obtain ⟨q, hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact cyclicOverCentralByPowerProducts H hH g hq
  have equiv : (∃ g : G, closure ((center G : Set G) ∪ {g}) = ⊤) ↔
      IsCyclic (G ⧸ center G) := by
    rw [isCyclic_iff_exists_zpowers_eq_top]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨(g : G ⧸ center G), (quotientOfCentreGeneratedByOneElement g).mp hg⟩
    · rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G) q
      exact ⟨g, (quotientOfCentreGeneratedByOneElement g).mpr hq⟩
  exact ⟨normal, abelian N central, equiv, fun h => abelian (center G) le_rfl (equiv.mp h)⟩

end Arche.Lessons.Cosets.Statements.CyclicOverCentral
