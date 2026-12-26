import Arche.Lessons.QuadraticForms.ThreeSquares

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.ThreeSquares

/-- Three squares cannot add up to -1 modulo 8, since a square is 0, 1 or 4. -/
private theorem modEight (x y z : ZMod 8) : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by
  have residues (t : ZMod 8) : t ^ 2 = 0 ∨ t ^ 2 = 1 ∨ t ^ 2 = 4 := by revert t; decide
  rcases residues x with h | h | h <;> rcases residues y with g | g | g <;>
    rcases residues z with f | f | f <;> rw [h, g, f] <;> decide

/-- Scale a solution to a primitive quadruple over the 2-adic integers.
After reduction modulo 8, one square equals 1, so the other three must sum to -1. -/
private theorem obstruction (m : ℕ) (x y z : ℚ_[2]) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * m + 7 := by
  intro h
  let v : Fin 4 → ℚ_[2] := ![x, y, z, 1]
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => ‖v j‖)
  have nz : v i ≠ 0 := by
    intro he
    have le := hi 3
    rw [he, norm_zero, show v 3 = 1 from rfl, norm_one] at le
    norm_num at le
  have bound (j) : ‖v j / v i‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hi j) (norm_nonneg _)
  let w (j : Fin 4) : ℤ_[2] := ⟨v j / v i, bound j⟩
  have eqn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = (8 * m + 7) * w 3 ^ 2 := by
    apply PadicInt.coe_inj.mp
    push_cast
    change (x / v i) ^ 2 + (y / v i) ^ 2 + (z / v i) ^ 2 = (8 * m + 7) * (1 / v i) ^ 2
    field_simp
    exact h
  let r : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have red := congrArg r eqn
  rw [map_add, map_add, map_pow, map_pow, map_pow, map_mul, map_add, map_mul,
      map_ofNat, map_natCast, map_ofNat, map_pow, show (8 : ZMod 8) = 0 by decide,
      zero_mul, zero_add, show (7 : ZMod 8) = -1 by decide, neg_one_mul] at red
  have one : r (w i) = 1 := by
    rw [show w i = 1 from Subtype.ext (div_self nz), map_one]
  fin_cases i
  · apply modEight (r (w 1)) (r (w 2)) (r (w 3))
    rw [show r (w 0) = 1 from one, one_pow] at red
    linear_combination red
  · apply modEight (r (w 0)) (r (w 2)) (r (w 3))
    rw [show r (w 1) = 1 from one, one_pow] at red
    linear_combination red
  · apply modEight (r (w 0)) (r (w 1)) (r (w 3))
    rw [show r (w 2) = 1 from one, one_pow] at red
    linear_combination red
  · apply modEight (r (w 0)) (r (w 1)) (r (w 2))
    rw [show r (w 3) = 1 from one, one_pow] at red
    linear_combination red

theorem necessary {n : ℕ} (h : ∃ x y z : ℚ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ¬ ∃ k m : ℕ, n = 4 ^ k * (8 * m + 7) := by
  obtain ⟨x, y, z, e⟩ := h
  rintro ⟨k, m, rfl⟩
  have eqn := congrArg (fun t : ℚ => (t : ℚ_[2])) e
  push_cast at eqn
  apply obstruction m (x / 2 ^ k) (y / 2 ^ k) (z / 2 ^ k)
  rw [show (4 : ℚ_[2]) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at eqn
  field_simp
  linear_combination eqn

/-- Claim m5. The reverse implication uses the existing local-to-global argument for
the diagonal form with coefficients 1, 1, 1, -n. -/
theorem certificate (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℚ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔
      ¬ ∃ k m : ℕ, n = 4 ^ k * (8 * m + 7) :=
  ⟨necessary, Arche.Lessons.QuadraticForms.ThreeSquares.rational hn⟩

end Arche.Lessons.Astra.ClaimsDevNtQuadraticHasseMinkowskiOneNewPrime1.ThreeSquares
