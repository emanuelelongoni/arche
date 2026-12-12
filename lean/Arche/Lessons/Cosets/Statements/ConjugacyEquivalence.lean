import Mathlib

namespace Arche.Lessons.Cosets.Statements.ConjugacyEquivalence

/-- Source: grp.cosets.conjugacy-equivalence. -/
theorem conjugacyEquivalence (G : Type*) [Group G] :
    Equivalence (IsConj : G → G → Prop) ∧
    ∀ x : G, {y : G | IsConj x y} = Set.range (fun g : G => g * x * g⁻¹) := by
  refine ⟨⟨IsConj.refl, IsConj.symm, IsConj.trans⟩, ?_⟩
  intro x
  ext y
  exact isConj_iff

end Arche.Lessons.Cosets.Statements.ConjugacyEquivalence
