import Arche.Lessons.First.W1Types.Paths
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.logic.objects.universes.bound-into-itself`, the problem "A list of
all families". Equations between families are the inductive type `Id` of `logic.typed.paths`, used only
through the transport.
-/

namespace Arche.Developments.BoundIntoItself.Claim6
open Arche.Lessons.First.W1Types.Paths (Id transport inv)

universe u v w

/-- From functions `X → ¬X` and `¬X → X` one gets an element of the empty type: the first gives an
element of `¬X`, the second then one of `X`. -/
def clash {X : Type u} (p : X → X → Empty) (q : (X → Empty) → X) : Empty :=
  (fun x => p x x) (q fun x => p x x)

/-- The claim `m6`. -/
theorem certificate :
    (∀ X : Type u, (X → X → Empty) → ((X → Empty) → X) → Nonempty Empty) ∧
    -- let `U` be a type with types `El a`, a name for `0`, and names for products (functions in both
    -- directions are enough); let `f` be a list of families over `A`
    (∀ (U : Type w) (El : U → Type u) (zero : U) (_ : El zero → Empty)
      (pi : ∀ a : U, (El a → U) → U) (_ : ∀ a b, El (pi a b) → ∀ x, El (b x))
      (_ : ∀ a b, (∀ x, El (b x)) → El (pi a b)) (A : Type v) (f : A → A → U),
      -- the family `P(x) = ¬(f x x)` is not on the list
      (∀ a, IsEmpty (Id (f a) fun x => pi (f x x) fun _ => zero)) ∧
      -- not even up to functions in both directions
      (¬ ∃ a, ∀ x, Nonempty (El (f a x) → El (f x x) → Empty) ∧
        Nonempty ((El (f x x) → Empty) → El (f a x))) ∧
      -- so not every family is on the list
      ((∀ P : A → U, Σ a, Id (f a) P) → Nonempty Empty)) ∧
    -- the same for families of types in `Type u`
    (∀ (A : Type v) (f : A → A → Type u), (∀ a, f a ≠ fun x => f x x → Empty) ∧
      (∃ P : A → Type u, ∀ a, ¬ ∀ x, Nonempty (f a x → P x) ∧ Nonempty (P x → f a x)) ∧
      ¬ ∀ P : A → Type u, ∃ a, f a = P) ∧
    -- the barber: nobody shaves exactly those who do not shave themselves
    (∀ (People : Type v) (shaves : People → People → Prop),
      ¬ ∃ a, ∀ x, shaves a x ↔ ¬ shaves x x) ∧
    -- numbered sentences about a number: "the sentence with the number `n` is not true of `n`" says the
    -- same as no sentence on the list
    (∀ S : ℕ → ℕ → Prop, ∃ P : ℕ → Prop, (∀ n, P n ↔ ¬ S n n) ∧ ∀ k, ¬ ∀ n, S k n ↔ P n) := by
  refine ⟨fun X p q => ⟨clash p q⟩, fun U El zero z pi out into A f => ?_, fun A f => ?_,
    fun _ s ⟨a, h⟩ => iff_not_self (h a), fun S => ⟨fun n => ¬ S n n, fun _ => Iff.rfl,
      fun k h => iff_not_self (h k)⟩⟩
  · have key : ∀ a, Id (f a) (fun x => pi (f x x) fun _ => zero) → Empty := fun a p =>
      clash (X := El (f a a))
        (fun y x => z (out _ _ (transport (fun P : A → U => El (P a)) p y) x))
        fun n => transport (fun P : A → U => El (P a)) (inv p) (into _ _ fun x => (n x).elim)
    refine ⟨fun a => ⟨fun p => (key a p).elim⟩, ?_, fun h => ⟨key _ (h _).2⟩⟩
    rintro ⟨a, h⟩
    obtain ⟨⟨p⟩, ⟨q⟩⟩ := h a
    exact (clash p q).elim
  · have key : ∀ a, ¬ ∀ x, Nonempty (f a x → f x x → Empty) ∧
        Nonempty ((f x x → Empty) → f a x) := fun a h =>
      let ⟨⟨p⟩, ⟨q⟩⟩ := h a
      (clash p q).elim
    have ne : ∀ a, f a ≠ fun x => f x x → Empty := fun a e =>
      key a fun x => by
        have e' : f a x = (f x x → Empty) := congrFun e x
        exact ⟨⟨cast e'⟩, ⟨cast e'.symm⟩⟩
    exact ⟨ne, ⟨_, key⟩, fun h => let ⟨a, e⟩ := h _; ne a e⟩

end Arche.Developments.BoundIntoItself.Claim6
