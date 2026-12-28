import Arche.Lessons.SumsOfSquares.FourSquares
import Arche.Lessons.QuadraticForms.ThreeSquares
import Mathlib

/-! Two squares and twice two squares; two squares and one doubled square. -/

namespace Arche.Lessons.Next.N5SquareSums.Representations

/-- Step 1. Every natural number is `a² + b² + x² + y²` with `x ≡ y` modulo `2`: among three
integers two have the same parity. -/
lemma fourSquares (n : ℕ) : ∃ a b x y : ℤ, (n : ℤ) = a^2+b^2+x^2+y^2 ∧ x % 2 = y % 2 := by
  obtain ⟨p, q, r, s, e⟩ := Arche.Lessons.SumsOfSquares.FourSquares.descent n
  have : p % 2 = q % 2 ∨ p % 2 = r % 2 ∨ q % 2 = r % 2 := by omega
  rcases this with h | h | h
  · exact ⟨r, s, p, q, by linarith, h⟩
  · exact ⟨q, s, p, r, by linarith, h⟩
  · exact ⟨p, s, q, r, by linarith, h⟩

/-- x.nt.counting-squares.two-doubled.solution. Every integer `n ≥ 0` is `a² + b² + 2c² + 2d²`. -/
theorem twoDoubled (n : ℕ) : ∃ a b c d : ℤ, (n : ℤ) = a^2 + b^2 + 2*c^2 + 2*d^2 := by
  obtain ⟨a, b, x, y, e, h⟩ := fourSquares n
  obtain ⟨c, hc⟩ : (2:ℤ) ∣ x + y := by omega
  obtain ⟨d, hd⟩ : (2:ℤ) ∣ x - y := by omega
  have hx : x = c + d := by omega
  have hy : y = c - d := by omega
  refine ⟨a, b, c, d, ?_⟩
  rw [e, hx, hy]
  ring

lemma square_mod (x : ℤ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · left; rw [show (2*k)^2 = 4*k^2 by ring]; omega
  · right; rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega

/-- A number `4^a (8b + 7)` is odd or divisible by `4`. -/
lemma special (a b : ℕ) : 4^a*(8*b+7) % 2 = 1 ∨ 4 ∣ 4^a*(8*b+7) := by
  rcases a with _ | a
  · left; omega
  · right; exact Dvd.dvd.mul_right (dvd_pow_self 4 a.succ_ne_zero) _

/-- Step 1. For odd `n` the number `2n` is `x² + y² + z²` with odd `x`, `y` and even `z`. -/
lemma threeSquares (n : ℕ) (hn : n % 2 = 1) :
    ∃ x y z : ℤ, 2*(n : ℤ) = x^2+y^2+z^2 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 0 := by
  have h : ¬ ∃ a b : ℕ, 2*n = 4^a*(8*b+7) := by
    rintro ⟨a, b, e⟩
    have := special a b
    rw [← e] at this
    omega
  obtain ⟨x, y, z, e⟩ :=
    (Arche.Lessons.QuadraticForms.ThreeSquares.threeSquares (2*n) (by omega)).mpr h
  push_cast at e
  have hx := square_mod x
  have hy := square_mod y
  have hz := square_mod z
  -- exactly two of the three squares are odd
  have : (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 0) ∨ (x % 2 = 1 ∧ z % 2 = 1 ∧ y % 2 = 0) ∨
      (y % 2 = 1 ∧ z % 2 = 1 ∧ x % 2 = 0) := by omega
  rcases this with h | h | h
  · exact ⟨x, y, z, e, h⟩
  · exact ⟨x, z, y, by linarith, h⟩
  · exact ⟨y, z, x, by linarith, h⟩

/-- x.nt.counting-squares.odd-numbers.solution. Every odd integer `n ≥ 1` is `a² + b² + 2c²`. -/
theorem oddNumbers (n : ℕ) (hn : Odd n) : ∃ a b c : ℤ, (n : ℤ) = a^2 + b^2 + 2*c^2 := by
  obtain ⟨x, y, z, e, hx, hy, hz⟩ := threeSquares n (Nat.odd_iff.mp hn)
  obtain ⟨a, ha⟩ : (2:ℤ) ∣ x + y := by omega
  obtain ⟨b, hb⟩ : (2:ℤ) ∣ x - y := by omega
  obtain ⟨c, hc⟩ : (2:ℤ) ∣ z := by omega
  have hx : x = a + b := by omega
  have hy : y = a - b := by omega
  refine ⟨a, b, c, ?_⟩
  rw [hx, hy, hc] at e
  linarith

end Arche.Lessons.Next.N5SquareSums.Representations
