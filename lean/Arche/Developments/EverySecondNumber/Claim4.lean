import Arche.Lessons.QuadraticForms.Formulas

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim4

open Arche.Lessons.QuadraticForms Shared OddPrimes TwoAdic PadicInt

/-!
Certificate for the claim `m4` of `dev.nt.quadratic.formulas.every-second-number`: the two tables of
the section "A sign for each pair".

The symbol `(a, b)` is `hilb a b`: it is 1 if `z ^ 2 = a x ^ 2 + b y ^ 2` has a solution other than
zero, and -1 otherwise. Rows and columns are in the order of the figure.
-/

/-- The numbers at the rows and columns of the upper table: 1, -1, 3, -3. -/
def three : Fin 4 → ℤ := ![1, -1, 3, -3]

/-- The numbers at the rows and columns of the lower table: 1, 5, -1, -5, 2, 10, -2, -10. -/
def two : Fin 8 → ℤ := ![1, 5, -1, -5, 2, 10, -2, -10]

/-- The upper table of the figure. A dark square is `-1`. -/
def tableThree : Fin 4 → Fin 4 → ℤˣ :=
  ![![1,  1,  1,  1],
    ![1,  1, -1, -1],
    ![1, -1, -1,  1],
    ![1, -1,  1, -1]]

/-- The lower table of the figure. A dark square is `-1`. -/
def tableTwo : Fin 8 → Fin 8 → ℤˣ :=
  ![![1,  1,  1,  1,  1,  1,  1,  1],
    ![1,  1,  1,  1, -1, -1, -1, -1],
    ![1,  1, -1, -1,  1,  1, -1, -1],
    ![1,  1, -1, -1, -1, -1,  1,  1],
    ![1, -1,  1, -1,  1, -1,  1, -1],
    ![1, -1,  1, -1, -1,  1, -1,  1],
    ![1, -1, -1,  1,  1, -1, -1,  1],
    ![1, -1, -1,  1, -1,  1,  1, -1]]

/-- The exponent of 3 in the numbers of the upper table. -/
def expThree : Fin 4 → ℕ := ![0, 0, 1, 1]

/-- The numbers of the upper table without the factor 3. -/
def unitThree : Fin 4 → ℤ := ![1, -1, 1, -1]

/-- The exponent of 2 in the numbers of the lower table. -/
def expTwo : Fin 8 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1]

/-- The numbers of the lower table without the factor 2. -/
def unitTwo : Fin 8 → ℤ := ![1, 5, -1, -5, 1, 5, -1, -5]

/-- The sign that tells whether a remainder modulo 3 is a square. -/
def sign (x : ZMod 3) : ℤˣ := if x = 2 then -1 else 1

/-- The number `ε` of the formula at 2, from the remainder modulo 8. -/
def e (x : ZMod 8) : ℕ := if x = 1 ∨ x = 5 then 0 else 1

/-- The number `ω` of the formula at 2, from the remainder modulo 8. -/
def w (x : ZMod 8) : ℕ := if x = 1 ∨ x = 7 then 0 else 1

/-- The upper table is right. -/
theorem symbols_three (i j : Fin 4) :
    hilb ((three i : ℤ) : ℚ_[3]) ((three j : ℤ) : ℚ_[3]) = tableThree i j := by
  have split (i : Fin 4) : ((three i : ℤ) : ℚ_[3]) =
      ((3 : ℕ) : ℚ_[3]) ^ (expThree i : ℤ) * ((unitThree i : ℤ_[3]) : ℚ_[3]) := by
    rw [show three i = 3 ^ expThree i * unitThree i by revert i; decide]
    push_cast; rw [zpow_natCast]
  have unit (i : Fin 4) : IsUnit (unitThree i : ℤ_[3]) := by
    rw [Arche.Lessons.Padic.Squares.unitRed, map_intCast]; revert i; decide
  have l (i : Fin 4) : leg (unitThree i : ℤ_[3]) = sign (unitThree i) := by
    have key : ∀ x : ZMod 3, IsSquare x ↔ x ≠ 2 := by decide
    unfold leg sign
    rw [map_intCast]
    by_cases h : (unitThree i : ZMod 3) = 2 <;> simp [key, h]
  rw [split i, split j, OddPrimes.formula (by decide) _ _ (unit i) (unit j), l, l]
  revert i j
  decide

/-- The lower table is right. -/
theorem symbols_two (i j : Fin 8) :
    hilb ((two i : ℤ) : ℚ_[2]) ((two j : ℤ) : ℚ_[2]) = tableTwo i j := by
  have split (i : Fin 8) : ((two i : ℤ) : ℚ_[2]) =
      (2 : ℚ_[2]) ^ (expTwo i : ℤ) * ((unitTwo i : ℤ_[2]) : ℚ_[2]) := by
    rw [show two i = 2 ^ expTwo i * unitTwo i by revert i; decide]
    push_cast; rw [zpow_natCast]
  have red (i : Fin 8) : r (unitTwo i : ℤ_[2]) = unitTwo i := map_intCast _ _
  have unit (i : Fin 8) : IsUnit (unitTwo i : ℤ_[2]) := by
    rw [rUnit, red]; revert i; decide
  have he (i : Fin 8) : eps (unitTwo i : ℤ_[2]) = (e (unitTwo i) : ℤ) := by
    rw [epsVal, red, e]; split <;> rfl
  have hw (i : Fin 8) : omega (unitTwo i : ℤ_[2]) = (w (unitTwo i) : ℤ) := by
    rw [omegaVal, red, w]; split <;> rfl
  rw [split i, split j, TwoAdic.formula _ _ (unit i) (unit j), he, he, hw, hw]
  norm_cast
  revert i j
  decide

/-- The claim `m4`. -/
theorem certificate :
    -- the two tables
    (∀ i j, hilb ((three i : ℤ) : ℚ_[3]) ((three j : ℤ) : ℚ_[3]) = tableThree i j) ∧
    (∀ i j, hilb ((two i : ℤ) : ℚ_[2]) ((two j : ℤ) : ℚ_[2]) = tableTwo i j) ∧
    -- the row of 1 has no value -1
    (∀ j, hilb ((three 0 : ℤ) : ℚ_[3]) ((three j : ℤ) : ℚ_[3]) ≠ -1) ∧
    (∀ j, hilb ((two 0 : ℤ) : ℚ_[2]) ((two j : ℤ) : ℚ_[2]) ≠ -1) ∧
    -- every other row has two values -1 among four, and four among eight
    (∀ i, i ≠ 0 → (Finset.univ.filter fun j =>
      hilb ((three i : ℤ) : ℚ_[3]) ((three j : ℤ) : ℚ_[3]) = -1).card = 2) ∧
    (∀ i, i ≠ 0 → (Finset.univ.filter fun j =>
      hilb ((two i : ℤ) : ℚ_[2]) ((two j : ℤ) : ℚ_[2]) = -1).card = 4) := by
  simp only [symbols_three, symbols_two]
  exact ⟨fun _ _ => trivial, fun _ _ => trivial, by decide, by decide, by decide, by decide⟩

end Arche.Developments.EverySecondNumber.Claim4
