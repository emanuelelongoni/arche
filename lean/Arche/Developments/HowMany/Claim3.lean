import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowMany.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.free.rank.how-many`, stated in "Without leaving the ring".
A family in `M` is a map `v : I → M`. The empty family is the case that `I` is empty.
-/

open Module Function

/-- The claim `m3`. -/
theorem certificate :
    (∀ (X : Type*) [Finite X] (f : X → X), (Surjective f → Injective f) ∧ (Injective f → Surjective f)) ∧
    (∀ (R M : Type*) [Ring R] [Subsingleton R] [AddCommGroup M] [Module R M],
      (∀ x : M, x = 0) ∧ ∀ (I : Type*) (v : I → M), ∃ b : Basis I R M, ⇑b = v) ∧
    (Injective (fun x : ℤ => 2 * x) ∧ ¬ Surjective (fun x : ℤ => 2 * x)) := by
  refine ⟨fun X _ f => ⟨Finite.injective_iff_surjective.2, Finite.injective_iff_surjective.1⟩,
    fun R M _ _ _ _ => ?_, fun x y h => ?_, fun h => ?_⟩
  · have : Subsingleton M := Module.subsingleton R M
    exact ⟨fun x => Subsingleton.elim _ _, fun I v =>
      ⟨Basis.ofRepr ⟨0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        funext fun _ => Subsingleton.elim _ _⟩⟩
  · dsimp only at h
    omega
  · obtain ⟨x, hx⟩ := h 1
    dsimp only at hx
    omega

end Arche.Developments.HowMany.Claim3
