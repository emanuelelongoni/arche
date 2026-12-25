import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CommonEigenvector
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.AbelianEigenvector
open Module Representation
open Arche.Lessons.GroupProofs.ExtensionsCharacters1

/-- The operators of an abelian group commute, so there is an invariant line: `v` is a common eigenvector. -/
lemma invariant_line {F G V : Type*} [Field F] [IsAlgClosed F] [CommGroup G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Nontrivial V] (ρ : Representation F G V) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ∃ c : F, ρ g v = c • v := by
  have comm (g h : G) : ρ g ∘ₗ ρ h = ρ h ∘ₗ ρ g := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_comm, map_mul]
  obtain ⟨v, hv, h⟩ := (CommonEigenvector.common_eigenvector.{_, 0, _} (F := F) V).1 (Set.range ρ)
    (by rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩; exact comm g h)
  exact ⟨v, hv, fun g => h _ ⟨g, rfl⟩⟩

/-- Certifies `grp.extensions.irreducibles-of-abelian-groups.proof-common-eigenvector`. The first clause is
the theorem; the second is the same proof for any abelian group, any algebraically closed field and a
finite-dimensional space. In both, `V` is the line through a common eigenvector `v`. -/
theorem one_dimensional :
    (∀ {G V : Type*} [CommGroup G] [Finite G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
      IsIrreducible ρ → finrank ℂ V = 1) ∧
    (∀ {F G V : Type*} [Field F] [IsAlgClosed F] [CommGroup G] [AddCommGroup V] [Module F V]
      [FiniteDimensional F V] (ρ : Representation F G V), IsIrreducible ρ →
      ∃ v : V, v ≠ 0 ∧ (∀ g, ∃ c : F, ρ g v = c • v) ∧ Submodule.span F {v} = ⊤ ∧ finrank F V = 1) := by
  refine ⟨fun {G V} _ _ _ _ ρ irr => ?_, fun {F G V} _ _ _ _ _ _ ρ irr => ?_⟩
  · have := (Shared.finite_dimensional irr).1
    have := Shared.nontrivial irr
    obtain ⟨v, hv, h⟩ := invariant_line ρ
    exact (Shared.line irr v hv h).2
  · have := Shared.nontrivial irr
    obtain ⟨v, hv, h⟩ := invariant_line ρ
    exact ⟨v, hv, h, Shared.line irr v hv h⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.AbelianEigenvector
