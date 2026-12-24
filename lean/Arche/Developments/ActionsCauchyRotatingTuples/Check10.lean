import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check10

abbrev C (n : ℕ) := Multiplicative (Fin n)
abbrev V := C 2 × C 2

theorem certificate (G : Type*) [Group G] [Finite G] (h : ∀ x : G, x ^ 3 = 1) :
    ((∃ n : ℕ, Nat.card G = 3 ^ n) ∧ Nat.card G ≠ 12 ∧ Nat.card G ≠ 18) ∧
    (Fintype.card (C 1) = 1 ∧ ∀ x : C 1, x ^ 3 = 1) ∧
    (Fintype.card (C 3 × C 3) = 9 ∧ ∀ x : C 3 × C 3, x ^ 3 = 1) ∧
    (Fintype.card (C 3 × C 3 × C 3) = 27 ∧ ∀ x : C 3 × C 3 × C 3, x ^ 3 = 1) := by
  have hp : IsPGroup 3 G := fun x => ⟨1, by simpa using h x⟩
  have odd : ¬2 ∣ Nat.card G := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
    have hh := orderOf_dvd_of_pow_eq_one (h x)
    rw [hx] at hh
    exact absurd hh (by decide)
  exact ⟨⟨hp.exists_card_eq, by omega, by omega⟩, by decide, by decide, by decide⟩

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check10
