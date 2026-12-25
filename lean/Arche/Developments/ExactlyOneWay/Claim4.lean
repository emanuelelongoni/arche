import Mathlib.LinearAlgebra.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim4

/-!
Certificate for the claim `m4` of `dev.mod.free.basis.exactly-one-way`, stated in the note on sums and products in the section
"A basis leaves maps free".
A family is a basis if it is linearly independent and spans the whole module.
-/

/-- The claim `m4`. -/
theorem certificate :
    -- the pairs with the projections are a product
    (∀ (R M N P : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
        [Module R N] [Module R P] (f : P →ₗ[R] M) (g : P →ₗ[R] N),
      ∃! h : P →ₗ[R] M × N, (∀ p, (h p).1 = f p) ∧ ∀ p, (h p).2 = g p) ∧
    -- the maps `m ↦ (m, 0)` and `n ↦ (0, n)` are linear
    (∀ (R M N : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N],
      (∃ j : M →ₗ[R] M × N, ∀ m, j m = (m, 0)) ∧ ∃ k : N →ₗ[R] M × N, ∀ n, k n = (0, n)) ∧
    -- and with them the pairs are a sum
    (∀ (R M N P : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
        [Module R N] [Module R P] (f : M →ₗ[R] P) (g : N →ₗ[R] P),
      ∃! h : M × N →ₗ[R] P, (∀ m, h (m, 0) = f m) ∧ ∀ n, h (0, n) = g n) ∧
    -- sets with `2` and `3` elements
    ∀ A B : Type*, Nat.card A = 2 → Nat.card B = 3 →
      Nat.card (A × B) = 6 ∧ Nat.card (A ⊕ B) = 5 := by
  refine ⟨fun R M N P _ _ _ _ _ _ _ f g => ⟨f.prod g, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩,
    fun R M N _ _ _ _ _ => ⟨⟨LinearMap.inl R M N, fun _ => rfl⟩, LinearMap.inr R M N, fun _ => rfl⟩,
    fun R M N P _ _ _ _ _ _ _ f g => ⟨f.coprod g, ⟨fun m => by simp, fun n => by simp⟩, ?_⟩,
    fun A B hA hB => ?_⟩
  · rintro h ⟨h₁, h₂⟩
    exact LinearMap.ext fun p => Prod.ext (h₁ p) (h₂ p)
  · rintro h ⟨h₁, h₂⟩
    refine LinearMap.ext fun ⟨m, n⟩ => ?_
    rw [LinearMap.coprod_apply, ← h₁, ← h₂, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  · have := Nat.finite_of_card_ne_zero (hA ▸ two_ne_zero)
    have := Nat.finite_of_card_ne_zero (hB ▸ three_ne_zero)
    rw [Nat.card_prod, Nat.card_sum, hA, hB]
    exact ⟨rfl, rfl⟩

end Arche.Developments.ExactlyOneWay.Claim4
