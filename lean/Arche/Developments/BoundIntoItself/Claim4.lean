import Mathlib.Logic.Small.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.logic.objects.universes.bound-into-itself`, stated in the section
"A staircase". The steps are the universes `Type u` of Lean.
-/

namespace Arche.Developments.BoundIntoItself.Claim4

universe u

/-- The type of all types in `Type u` with an operation -/
abbrev WithOperation : Type (u + 1) := Σ A : Type u, (A × A → A)

/-- There is no injective map from `Type u` to a type in `Type u`. -/
theorem no_injection (A : Type u) (f : Type u → A) : ¬ Function.Injective f := fun h =>
  not_small_type.{u, u} (small_of_injective h)

/-- The claim `m4`. -/
theorem certificate :
    -- `Type u` lies in `Type (u + 1)`, and so does the type of all types in `Type u` with an operation
    (∃ V : Type (u + 1), V = Type u) ∧
    (∃ V : Type (u + 1), V = Σ A : Type u, (A × A → A)) ∧
    -- each type in `Type u` has a copy in `Type (u + 1)`
    (∀ A : Type u, ∃ B : Type (u + 1), Nonempty (A ≃ B)) ∧
    -- for a type `A` in `Type u` no map from `Type u` to `A` is injective, no map from `A` to `Type u` is
    -- surjective, and `A` is not equivalent to `Type u`
    (∀ A : Type u, (∀ f : Type u → A, ¬ Function.Injective f) ∧
      (∀ g : A → Type u, ¬ Function.Surjective g) ∧ IsEmpty (A ≃ Type u)) ∧
    -- the type of all types with an operation has no copy in `Type u` either
    (∀ A : Type u, (∀ f : WithOperation.{u} → A, ¬ Function.Injective f) ∧
      IsEmpty (A ≃ WithOperation.{u})) := by
  have op : ∀ (A : Type u) (f : WithOperation.{u} → A), ¬ Function.Injective f := fun A f h =>
    no_injection A (fun X => f ⟨X, Prod.fst⟩) fun X Y e => congrArg Sigma.fst (h e)
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun A => ⟨ULift.{u + 1} A, ⟨Equiv.ulift.symm⟩⟩,
    fun A => ⟨no_injection A, fun g => Function.not_surjective_Type.{u, u} g,
      ⟨fun e => no_injection A e.symm e.symm.injective⟩⟩,
    fun A => ⟨op A, ⟨fun e => op A e.symm e.symm.injective⟩⟩⟩

end Arche.Developments.BoundIntoItself.Claim4
