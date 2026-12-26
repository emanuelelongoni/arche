import Arche.Lessons.QuadraticForms.TwoAdic

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim1

open Arche.Lessons.QuadraticForms Arche.Lessons.Padic Shared OddPrimes TwoAdic

/-!
Certificate for the claim `m1` of `dev.nt.quadratic.ternary.down-and-up`, stated in the opening.
-/

/-- In the 2-adic numbers the second equation has only the solution zero. -/
theorem fails_two : ¬ Solvable (46 : ℚ_[2]) 61 := by
  have red (c : ℤ) : r (c : ℤ_[2]) = (c : ZMod 8) := map_intCast _ _
  have u : IsUnit ((23 : ℤ) : ℤ_[2]) := by rw [rUnit, red]; decide
  have w : IsUnit ((61 : ℤ) : ℤ_[2]) := by rw [rUnit, red]; decide
  have h := twoTimes u w
  rw [omegaVal, epsVal, epsVal, red, red] at h
  rw [← hilb_neg, show (46 : ℚ_[2]) = 2 * ((23 : ℤ) : ℤ_[2]) by
      rw [PadicInt.coe_intCast]; norm_num,
    show (61 : ℚ_[2]) = ((61 : ℤ) : ℤ_[2]) by
      rw [PadicInt.coe_intCast]; norm_num, h]
  decide

/-- The number 23 is a prime. -/
instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- In the 23-adic numbers the second equation has only the solution zero. -/
theorem fails_twentythree : ¬ Solvable (46 : ℚ_[23]) 61 := by
  have u : IsUnit ((2 : ℤ) : ℤ_[23]) := by rw [Squares.unitRed, map_intCast]; decide
  have w : IsUnit ((61 : ℤ) : ℤ_[23]) := by rw [Squares.unitRed, map_intCast]; decide
  have h := oneZero (by norm_num) u w
  have l : ¬ leg ((61 : ℤ) : ℤ_[23]) = 1 := by rw [leg_one, map_intCast]; decide
  rw [← h, hilb_one, PadicInt.coe_intCast, PadicInt.coe_intCast] at l
  norm_num at l
  exact l

/-- Without a solution other than zero every solution is zero. -/
theorem only_zero {K : Type*} [Field K] {a b : K} (h : ¬ Solvable a b) (x y z : K)
    (e : z ^ 2 = a * x ^ 2 + b * y ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_contra n
  exact h ⟨x, y, z, by simpa using n, e⟩

/-- For `x` and `y` at most 4 no `z` below 48 gives a solution. Larger `z` have too large a square. -/
theorem small : ∀ x y : Fin 5, ¬ (x = 0 ∧ y = 0) →
    (∀ z : Fin 48, (z : ℕ) ^ 2 ≠ 46 * (x : ℕ) ^ 2 + 59 * (y : ℕ) ^ 2) ∧
    (∀ z : Fin 48, (z : ℕ) ^ 2 ≠ 46 * (x : ℕ) ^ 2 + 61 * (y : ℕ) ^ 2) := by decide

/-- The claim `m1`. -/
theorem certificate :
    -- the solution in integers of the first equation
    (39 : ℤ) ^ 2 = 46 * 1 ^ 2 + 59 * 5 ^ 2 ∧
    -- with `x` and `y` at most 4 there is none for either of them
    (∀ x y : ℤ, 0 ≤ x → x ≤ 4 → 0 ≤ y → y ≤ 4 → ¬ (x = 0 ∧ y = 0) →
      ¬ IsSquare (46 * x ^ 2 + 59 * y ^ 2) ∧ ¬ IsSquare (46 * x ^ 2 + 61 * y ^ 2)) ∧
    -- the second equation has only the solution zero at 2, at 23 and in the rational numbers
    (∀ x y z : ℚ_[2], z ^ 2 = 46 * x ^ 2 + 61 * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : ℚ_[23], z ^ 2 = 46 * x ^ 2 + 61 * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : ℚ, z ^ 2 = 46 * x ^ 2 + 61 * y ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    -- the first has a solution other than zero at every place
    (∃ x y z : ℝ, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = 46 * x ^ 2 + 59 * y ^ 2) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℚ_[p], (x, y, z) ≠ (0, 0, 0) ∧
      z ^ 2 = 46 * x ^ 2 + 59 * y ^ 2) := by
  refine ⟨by norm_num, fun x y hx hx' hy hy' ne => ?_, only_zero fails_two,
    only_zero fails_twentythree, fun x y z e => ?_, ⟨1, 5, 39, by simp, by norm_num⟩,
    fun p _ => ⟨1, 5, 39, by simp, by norm_num⟩⟩
  · lift x to ℕ using hx
    lift y to ℕ using hy
    have s := small ⟨x, by omega⟩ ⟨y, by omega⟩ (by simpa [Fin.ext_iff] using ne)
    have bx : x ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hb : y ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have root (n : ℕ) (hn : n < 48 ^ 2) (sq : IsSquare (n : ℤ)) : ∃ z : Fin 48, (z : ℕ) ^ 2 = n := by
      obtain ⟨z, hz⟩ := sq
      have k : z.natAbs ^ 2 = n := by zify; rw [sq_abs, sq, hz]
      exact ⟨⟨z.natAbs, lt_of_pow_lt_pow_left₀ 2 (by norm_num) (k ▸ hn)⟩, k⟩
    constructor
    · intro sq
      obtain ⟨z, hz⟩ := root (46 * x ^ 2 + 59 * y ^ 2) (by omega) (by push_cast; exact sq)
      exact s.1 z hz
    · intro sq
      obtain ⟨z, hz⟩ := root (46 * x ^ 2 + 61 * y ^ 2) (by omega) (by push_cast; exact sq)
      exact s.2 z hz
  · have h := only_zero fails_two x y z (by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[2]) e)
    exact_mod_cast h

end Arche.Developments.DownAndUp.Claim1
