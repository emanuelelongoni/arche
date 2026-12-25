import Mathlib.Data.Int.GCD
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
sections "Smaller numbers, the same question", "What else stays the same", "Keeping the books" and
"One way, and all the others".
-/

/-- The numbers reached from `a` and `b`: all `ax + by` with integers `x`, `y`. -/
def reached (a b : ℤ) : Set ℤ := {n | ∃ x y : ℤ, n = a * x + b * y}

/-- The common divisors of `a` and `b`, of either sign. -/
def commonDivisors (a b : ℤ) : Set ℤ := {t | t ∣ a ∧ t ∣ b}

/-- A line `(n, x, y)` of the table is right if `n = 1071 x + 462 y`. -/
def Right (l : ℤ × ℤ × ℤ) : Prop := l.1 = 1071 * l.2.1 + 462 * l.2.2

theorem reached_step (a b q r : ℤ) (h : a = q * b + r) : reached a b = reached b r := by
  subst h
  ext n
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨q * x + y, x, by ring⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨y, x - q * y, by ring⟩

theorem commonDivisors_step (a b q r : ℤ) (h : a = q * b + r) :
    commonDivisors a b = commonDivisors b r := by
  subst h
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, (dvd_add_right (h2.mul_left q)).mp h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨dvd_add (h1.mul_left q) h2, h1⟩

theorem reached_1071 : reached 1071 462 = {n | 21 ∣ n} := by
  rw [reached_step 1071 462 2 147 (by norm_num), reached_step 462 147 3 21 (by norm_num),
    reached_step 147 21 7 0 (by norm_num)]
  ext n
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, 0, by ring⟩

/-- The claim `m2`. -/
theorem certificate :
    -- if `a = qb + r`, the pairs `a, b` and `b, r` reach the same numbers and have the same common
    -- divisors
    (∀ a b q r : ℤ, a = q * b + r →
      reached a b = reached b r ∧ commonDivisors a b = commonDivisors b r) ∧
    -- changing the sign of `a` or of `b` changes neither set
    (∀ a b : ℤ, reached (-a) b = reached a b ∧ reached a (-b) = reached a b ∧
      commonDivisors (-a) b = commonDivisors a b ∧ commonDivisors a (-b) = commonDivisors a b) ∧
    -- the three divisions, with remainders in the right range
    (((1071 : ℤ) = 2 * 462 + 147 ∧ (0 : ℤ) ≤ 147 ∧ (147 : ℤ) < 462) ∧
      ((462 : ℤ) = 3 * 147 + 21 ∧ (0 : ℤ) ≤ 21 ∧ (21 : ℤ) < 147) ∧
      (147 : ℤ) = 7 * 21 + 0) ∧
    -- the numbers reached from 1071 and 462 are the multiples of 21
    reached 1071 462 = {n | 21 ∣ n} ∧
    -- their common divisors are the divisors of 21
    commonDivisors 1071 462 = {t | t ∣ 21} ∧
    -- each of the five lines `(n, x, y)` of the table satisfies `n = 1071 x + 462 y`
    (Right (1071, 1, 0) ∧ Right (462, 0, 1) ∧ Right (147, 1, -2) ∧ Right (21, -3, 7) ∧
      Right (0, 22, -51)) ∧
    -- each line from the third on is the line two places above minus the quotient times the line
    -- just above
    (((147, 1, -2) : ℤ × ℤ × ℤ) = (1071, 1, 0) - (2 : ℤ) • (462, 0, 1) ∧
      ((21, -3, 7) : ℤ × ℤ × ℤ) = (462, 0, 1) - (3 : ℤ) • (147, 1, -2) ∧
      ((0, 22, -51) : ℤ × ℤ × ℤ) = (147, 1, -2) - (7 : ℤ) • (21, -3, 7)) ∧
    -- 100 is not reached
    (100 : ℤ) ∉ reached 1071 462 ∧
    -- 42 is reached by (-6, 14) and by (16, -37)
    (42 : ℤ) = 1071 * (-6) + 462 * 14 ∧ (42 : ℤ) = 1071 * 16 + 462 * (-37) := by
  refine ⟨fun a b q r h => ⟨reached_step a b q r h, commonDivisors_step a b q r h⟩,
    fun a b => ⟨?_, ?_, ?_, ?_⟩, by norm_num, reached_1071, ?_, by norm_num [Right],
    by norm_num, ?_, by norm_num, by norm_num⟩
  · ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨-x, y, by rw [h]; ring⟩, fun ⟨x, y, h⟩ => ⟨-x, y, by rw [h]; ring⟩⟩
  · ext n
    exact ⟨fun ⟨x, y, h⟩ => ⟨x, -y, by rw [h]; ring⟩, fun ⟨x, y, h⟩ => ⟨x, -y, by rw [h]; ring⟩⟩
  · ext t
    simp [commonDivisors]
  · ext t
    simp [commonDivisors]
  · rw [commonDivisors_step 1071 462 2 147 (by norm_num),
      commonDivisors_step 462 147 3 21 (by norm_num),
      commonDivisors_step 147 21 7 0 (by norm_num)]
    ext t
    simp [commonDivisors]
  · rw [reached_1071]
    norm_num

end Arche.Developments.ReachedFromTwo.Claim2
