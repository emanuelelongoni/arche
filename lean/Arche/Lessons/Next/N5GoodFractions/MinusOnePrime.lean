import Arche.Lessons.Next.N5GoodFractions.Mirror
import Arche.Lessons.Approximation.Pell
import Arche.Lessons.SumsOfSquares.Triples

/-!
Pell's equation with minus one for a prime that is one modulo four
(`nt.good-fractions.minus-one-prime`).
-/

namespace Arche.Lessons.Next.N5GoodFractions.MinusOnePrime

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.SumsOfSquares.Triples (factors)

variable {p : ℕ}

/-- The solution with plus one and the least `y`, in natural numbers. -/
lemma leastSolution (hp : p.Prime) : ∃ x y : ℕ, 1 ≤ y ∧ x^2 = p*y^2 + 1 ∧
    ∀ u v : ℕ, 1 ≤ v → u^2 = p*v^2 + 1 → y ≤ v := by
  classical
  have ex : ∃ y : ℕ, 1 ≤ y ∧ ∃ x : ℕ, x^2 = p*y^2 + 1 := by
    obtain ⟨x, y, hx, hy, e⟩ := Approximation.Pell.existsPositive hp.one_lt.le
      hp.prime.not_isSquare
    lift x to ℕ using by omega
    lift y to ℕ using by omega
    exact ⟨y, by omega, x, by zify; linarith⟩
  obtain ⟨h1, x, e⟩ := Nat.find_spec ex
  exact ⟨x, Nat.find ex, h1, e, fun u v hv h => Nat.find_min' ex ⟨hv, u, h⟩⟩

/-- Step 1. In a solution with plus one `x` is odd and `y` is even. -/
lemma parity (h4 : p % 4 = 1) {x y : ℕ} (e : x^2 = p*y^2 + 1) : Odd x ∧ Even y := by
  have hx : Odd x := by
    by_contra h
    obtain ⟨u, rfl⟩ := Nat.not_odd_iff_even.mp h
    have hy : Odd y := by
      by_contra h'
      obtain ⟨w, rfl⟩ := Nat.not_odd_iff_even.mp h'
      have : 4*u^2 = 4*(p*w^2) + 1 := by linear_combination e
      omega
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨c, hc⟩ : ∃ c, p = 4*c + 1 := ⟨p/4, by omega⟩
    have : 4*u^2 = 4*(p*(w^2+w) + c) + 2 := by
      have : (u+u)^2 = p*(4*(w^2+w)) + p + 1 := by linear_combination e
      nlinarith
    omega
  refine ⟨hx, ?_⟩
  by_contra h
  obtain ⟨w, rfl⟩ := Nat.not_even_iff_odd.mp h
  obtain ⟨u, rfl⟩ := hx
  have hodd : Odd (p*(2*w+1)^2) := by
    have : Odd p := Nat.odd_iff.mpr (by omega)
    exact this.mul (odd_two_mul_add_one w).pow
  obtain ⟨c, hc⟩ := hodd
  have : 2*(2*u^2 + 2*u) + 1 = 2*c + 1 + 1 := by rw [← hc]; linear_combination e
  omega

/-- Steps 2 and 3. The equation with minus one has a solution. -/
theorem minusOne (hp : p.Prime) (h4 : p % 4 = 1) : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a^2 + 1 = p*b^2 := by
  obtain ⟨x, y, y1, e, least⟩ := leastSolution hp
  obtain ⟨⟨u, rfl⟩, w, rfl⟩ := parity h4 e
  have w1 : 0 < w := by omega
  -- the factors `(x-1)/2 = u` and `(x+1)/2 = u + 1`
  have pr : u*(u+1) = p*w^2 := by nlinarith
  have u1 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · have : 0 < p*w^2 := Nat.mul_pos hp.pos (by positivity)
      omega
    · exact h
  have co : u.Coprime (u+1) := by simp
  rcases hp.dvd_mul.mp (Dvd.intro _ pr.symm) with ⟨v, hv⟩ | ⟨v, hv⟩
  · -- `(x+1)/2 = a²`, `(x-1)/2 = p b²` gives a smaller solution
    exfalso
    have v1 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have e1 : v*(u+1) = w^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← pr, ← mul_assoc, ← hv]
    obtain ⟨hb, ha⟩ := factors v1 u.succ_pos w1 (co.coprime_dvd_left ⟨p, by rw [hv, mul_comm]⟩) e1
    set b := v.gcd w
    have bw : b ≤ w := Nat.gcd_le_right _ w1
    have b1 : 1 ≤ b := Nat.gcd_pos_of_pos_right _ w1
    have := least _ b b1 (by rw [← ha, ← hb, ← hv])
    omega
  · have v1 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have e1 : u*v = w^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← pr, hv]; ring
    obtain ⟨ha, hb⟩ := factors u1 v1 w1 (co.coprime_dvd_right ⟨p, by rw [hv, mul_comm]⟩) e1
    exact ⟨_, _, Nat.gcd_pos_of_pos_right _ w1, Nat.gcd_pos_of_pos_right _ w1,
      (congrArg (· + 1) ha.symm).trans (hv.trans (congrArg (p * ·) hb))⟩

/-- nt.good-fractions.minus-one-prime.proof. For a prime `p` with `p ≡ 1 (mod 4)` the equation
`x² - py² = -1` has a solution in integers. The least period `l` of the digits `a₁, a₂, …` of `√p`
is odd, and for `l = 2m-1` the complete quotient `α_m = (P + √p)/Q` in its middle has positive
integers `P`, `Q` with `p = P² + Q²`. -/
theorem minus_one_prime (hp : p.Prime) (h4 : p % 4 = 1) :
    (∃ x y : ℤ, x^2 - p*y^2 = -1) ∧
    (∃ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √p (k+l) = a √p k} l) ∧
    ∀ l, IsLeast {l | 1 ≤ l ∧ ∀ k ≥ 1, a √p (k+l) = a √p k} l →
      Odd l ∧ ∃ m, l = 2*m-1 ∧
        ∃ P Q : ℤ, 0 < P ∧ 0 < Q ∧ t √p m = (P + √p)/Q ∧ (p:ℤ) = P^2 + Q^2 := by
  have ns := hp.prime.not_isSquare
  have sol : ∃ x y : ℤ, x^2 - p*y^2 = -1 := by
    obtain ⟨u, v, -, -, e⟩ := minusOne hp h4
    exact ⟨u, v, by zify at e; linarith⟩
  obtain ⟨ex, C⟩ := NumberFieldUnits.PellFraction.certificate hp.two_le ns
  refine ⟨sol, ?_, fun l hl => ?_⟩
  · classical
    exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩
  · have odd := (C l hl).2.2.mp sol
    obtain ⟨n, hn⟩ := odd
    exact ⟨⟨n, hn⟩, n+1, by omega, (Mirror.mirror.2 p hp.two_le ns l hl).2 (n+1) (by omega)⟩

end Arche.Lessons.Next.N5GoodFractions.MinusOnePrime
