import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.logic.objects.universes.bound-into-itself`, stated in the section
"What one would like to have". The universe is `Type u`, whose elements are types themselves; the first
part is also stated for any type `U` with a type `El a` for each `a : U`.
-/

namespace Arche.Developments.BoundIntoItself.Claim1

universe u v w

/-- The claim `m1`. -/
theorem certificate :
    -- `λ A. λ x. x` is an element of the product over `A : U` of `A → A`, for every `U`
    (∀ (U : Type v) (El : U → Type w), ∃ I : ∀ A : U, El A → El A, ∀ A x, I A x = x) ∧
    (∃ I : ∀ A : Type u, A → A, ∀ A x, I A x = x) ∧
    -- a type with a way to make one element from any two is an element of the sum, and each element of
    -- the sum is such a pair
    (∀ (A : Type u) (m : A × A → A), ∃ s : Σ A : Type u, (A × A → A), s = ⟨A, m⟩) ∧
    (∀ s : Σ A : Type u, (A × A → A), ∃ (A : Type u) (m : A × A → A), s = ⟨A, m⟩) ∧
    -- a family over `A` is a function `A → Type u`: such a function gives a type for each `a : A`, and
    -- whenever a type `E` is spread over `A` by a map `p`, the types over the `a : A` are such a
    -- function, and `E` is their sum
    (∀ (A E : Type u) (p : E → A), ∃ (P : A → Type u) (e : E ≃ Σ a, P a), ∀ x, (e x).1 = p x) ∧
    -- a family over the numbers can be defined by recursion, in exactly one way
    (∀ (X : Type u) (S : ℕ → Type u → Type u),
      ∃! P : ℕ → Type u, P 0 = X ∧ ∀ n, P (n + 1) = S n (P n)) := by
  refine ⟨fun U El => ⟨fun _ x => x, fun _ _ => rfl⟩, ⟨fun _ x => x, fun _ _ => rfl⟩,
    fun A m => ⟨_, rfl⟩, fun s => ⟨s.1, s.2, rfl⟩,
    fun A E p => ⟨fun a => {x // p x = a}, (Equiv.sigmaFiberEquiv p).symm, fun _ => rfl⟩,
    fun X S => ⟨fun n => Nat.rec X S n, ⟨rfl, fun _ => rfl⟩, fun P h => ?_⟩⟩
  funext n
  induction n with
  | zero => exact h.1
  | succ n ih => rw [h.2, ih]

end Arche.Developments.BoundIntoItself.Claim1
