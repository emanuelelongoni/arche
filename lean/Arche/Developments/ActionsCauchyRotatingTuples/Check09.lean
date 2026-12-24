import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check09

abbrev C (n : ℕ) := Multiplicative (Fin n)
abbrev V := C 2 × C 2

theorem certificate (G : Type*) [Group G] [Fintype G] (p : ℕ) [Fact p.Prime] :
    (p ∣ Fintype.card G → ∃ x : G, orderOf x = p) ∧
    (Nat.Prime 2 ∧ 4 = 2 ^ 2 ∧ Fintype.card V = 4 ∧ 4 ∣ Fintype.card V ∧
      ∀ x : V, orderOf x ≠ 4) ∧
    (Fintype.card (C 3) = 3 ∧ 2 < Fintype.card (C 3) ∧ ¬2 ∣ Fintype.card (C 3) ∧
      ∀ x : C 3, orderOf x ≠ 2) := by
  refine ⟨exists_prime_orderOf_dvd_card p, ⟨by decide, rfl, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, ?_⟩⟩
  · intro x h
    have := orderOf_dvd_of_pow_eq_one (show x ^ 2 = 1 from
      (by decide : ∀ y : V, y ^ 2 = 1) x)
    rw [h] at this
    exact absurd this (by decide)
  · intro x h
    exact (by decide : ¬2 ∣ Fintype.card (C 3)) (h ▸ (orderOf_dvd_card : orderOf x ∣ Fintype.card (C 3)))

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check09
