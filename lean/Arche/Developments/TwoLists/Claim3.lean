import Arche.Lessons.First.W2Laws.Derivation

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim3
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation

/-!
Certificate for the claim `m3` of `dev.alg.closure.models-laws.two-lists`, the side of the laws.

`Derives E t t'` says that `t ≈ t'` is reached from the identities of `E` in finitely many steps by the rules:
what is given, `t ≈ t`, symmetry, transitivity, the same operation on both sides, and inserting terms for the
variables. The set `X` of variables and the signature are arbitrary, and algebras may be empty.
-/

universe s v x

/-- The claim `m3`. -/
theorem certificate (σ : Signature.{s}) (X : Type x) (E : Set (Term σ X × Term σ X)) :
    -- an identity that holds in every algebra in which all identities of `E` hold is derivable from `E`
    (∀ t t' : Term σ X,
      (∀ A : Alg.{s, max s x} σ, (∀ p ∈ E, Holds A p.1 p.2) → Holds A t t') → Derives E t t') ∧
    -- the terms themselves give the counterexample: one algebra in which `E` holds, and in which nothing holds
    -- that is not derivable from `E`
    (∃ A : Alg.{s, max s x} σ, (∀ p ∈ E, Holds A p.1 p.2) ∧
      ∀ t t' : Term σ X, Holds A t t' ↔ Derives E t t') ∧
    -- an identity that is derivable from `E` holds in all algebras in which `E` holds, of any size
    ∀ t t' : Term σ X, Derives E t t' →
      ∀ A : Alg.{s, v} σ, (∀ p ∈ E, Holds A p.1 p.2) → Holds A t t' := by
  have model {A : Alg.{s, v} σ} (hA : ∀ p ∈ E, Holds A p.1 p.2) : Model E A := fun p q m => hA (p, q) m
  refine ⟨fun t t' h => complete fun A hA => h A fun p m => hA p.1 p.2 m,
    ⟨(theta E).quotient, fun p m => quotient_model p.1 p.2 m, fun t t' => ⟨fun h => ?_, fun h =>
      sound h quotient_model⟩⟩, fun t t' h A hA => sound h (model hA)⟩
  have e := h fun y => (theta E).proj (.var y)
  have val (u : Term σ X) : value (fun y => (theta E).proj (.var y)) u = (theta E).proj u :=
    (evaluation_unique (theta E).proj u).symm
  rw [val, val] at e
  exact ((theta E).proj_eq t t').mp e

end Arche.Developments.TwoLists.Claim3
