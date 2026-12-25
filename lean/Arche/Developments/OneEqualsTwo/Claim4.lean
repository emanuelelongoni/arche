import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.laws.rank.one-equals-two`, "The pause on the field with two
elements". `ZMod 2` is the field with two elements.
-/

open Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ}

/-- The space is free on its basis: a linear map to the field is given by its values there. -/
theorem free (b : Basis (Fin n) (ZMod 2) V) (a : Fin n → ZMod 2) :
    ∃! f : V →ₗ[ZMod 2] ZMod 2, ∀ i, f (b i) = a i :=
  ⟨b.constr ℕ a, fun i => b.constr_basis ℕ a i, fun _ hg =>
    b.ext fun i => (hg i).trans (b.constr_basis ℕ a i).symm⟩

/-- So there are `2 ^ n` linear maps to the field. -/
theorem card_maps (b : Basis (Fin n) (ZMod 2) V) : Nat.card (V →ₗ[ZMod 2] ZMod 2) = 2 ^ n := by
  rw [← Nat.card_congr (b.constr ℕ).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- A vector is given by its `n` coordinates, so there are `2 ^ n` vectors. -/
theorem card_vectors (b : Basis (Fin n) (ZMod 2) V) : Nat.card V = 2 ^ n := by
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The claim `m4`. -/
theorem certificate (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (n : ℕ)
    (b : Basis (Fin n) (ZMod 2) V) :
    -- to each choice of values on the basis there is exactly one linear map to the field
    (∀ a : Fin n → ZMod 2, ∃! f : V →ₗ[ZMod 2] ZMod 2, ∀ i, f (b i) = a i) ∧
    -- there are `2 ^ n` linear maps to the field and `2 ^ n` vectors
    Nat.card (V →ₗ[ZMod 2] ZMod 2) = 2 ^ n ∧ Nat.card V = 2 ^ n ∧
    -- another basis with `m` elements has `n` elements
    ∀ (m : ℕ) (_ : Basis (Fin m) (ZMod 2) V), 2 ^ n = 2 ^ m ∧ n = m := by
  refine ⟨free b, card_maps b, card_vectors b, fun m c => ?_⟩
  have e : 2 ^ n = 2 ^ m := (card_maps b).symm.trans (card_maps c)
  exact ⟨e, Nat.pow_right_injective le_rfl e⟩

end Arche.Developments.OneEqualsTwo.Claim4
