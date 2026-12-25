import Arche.Lessons.QuadraticForms.Formulas

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim10

open Arche.Lessons.QuadraticForms Shared OddPrimes

/-!
Certificate for the claim `m10` of `dev.nt.quadratic.formulas.every-second-number`: the problem "Sums
of two squares". The exponent of `p` in a p-adic number other than zero is its `valuation`, and
`multiplicity p n` says how many times `p` divides the positive integer `n`.
-/

/-- The number `p ^ α u` with a unit `u` has the exponent `α`. -/
theorem exponent {p : ℕ} [Fact p.Prime] (α : ℤ) {u : ℤ_[p]} (hu : IsUnit u) :
    ((p : ℚ_[p]) ^ α * u).valuation = α := by
  have h : (u : ℚ_[p]).valuation = 0 := by
    have n := Padic.norm_eq_zpow_neg_valuation (unitNe hu)
    rw [PadicInt.norm_coe, PadicInt.isUnit_iff.mp hu] at n
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (zpow_eq_one_iff_right₀ (by positivity) one.ne').mp n.symm
    omega
  rw [Padic.valuation_mul (zpow_ne_zero _ pNe) (unitNe hu), Padic.valuation_zpow,
    Padic.valuation_p, h]
  ring

/-- For a unit `e` that is not a square, a number other than zero has the form `z ^ 2 - e x ^ 2`
exactly if its exponent of `p` is even. -/
theorem reached_iff {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {e : ℤ_[p]} (he : IsUnit e)
    (sq : ¬ IsSquare e) {b : ℚ_[p]} (hb : b ≠ 0) :
    (∃ z x : ℚ_[p], b = z ^ 2 - e * x ^ 2) ↔ Even b.valuation := by
  have sq' : ¬ IsSquare (e : ℚ_[p]) := by rwa [Arche.Lessons.Padic.Squares.integralSquare e he]
  have l : leg e = -1 :=
    Int.units_ne_iff_eq_neg.mp fun h => sq' ((leg_square h2 he).mpr h)
  obtain ⟨α, u, hu, rfl⟩ := Formulas.form b hb
  rw [exponent α hu, ← isNorm sq', ← hilb_one, swap,
    show (e : ℚ_[p]) = (p : ℚ_[p]) ^ (0 : ℤ) * e by simp, OddPrimes.formula h2 0 α he hu, l]
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' α
  · rw [evenPow]; simp
  · rw [oddPow]; simp

/-- If -1 is a square, every number is a sum of two squares. -/
theorem all_sums {p : ℕ} [Fact p.Prime] (h1 : p % 4 = 1) (b : ℚ_[p]) :
    ∃ x y : ℚ_[p], b = x ^ 2 + y ^ 2 := by
  obtain ⟨i, hi⟩ := (Arche.Lessons.Padic.Squares.minusOne p).mpr h1
  exact ⟨(b + 1) / 2, i * (b - 1) / 2, by linear_combination (b - 1) ^ 2 / 4 * hi⟩

/-- If -1 is not a square, the exponent of `p` decides. -/
theorem sum_iff {p : ℕ} [Fact p.Prime] (h3 : p % 4 = 3) {b : ℚ_[p]} (hb : b ≠ 0) :
    (∃ x y : ℚ_[p], b = x ^ 2 + y ^ 2) ↔ Even b.valuation := by
  have he : IsUnit (-1 : ℤ_[p]) := isUnit_one.neg
  have sq : ¬ IsSquare (-1 : ℤ_[p]) := by
    rw [← Arche.Lessons.Padic.Squares.integralSquare _ he]
    push_cast
    rw [Arche.Lessons.Padic.Squares.minusOne p]
    omega
  rw [← reached_iff (by omega) he sq hb]
  push_cast
  simp only [neg_one_mul, sub_neg_eq_add]

/-- A positive integer that is a sum of two rational squares. -/
theorem integers {n : ℕ} (hn : 0 < n) (h : ∃ x y : ℚ, (n : ℚ) = x ^ 2 + y ^ 2) (p : ℕ)
    (hp : p.Prime) (h3 : p % 4 = 3) : Even (multiplicity p n) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, h⟩ := h
  have h' : (n : ℚ_[p]) = (x : ℚ_[p]) ^ 2 + (y : ℚ_[p]) ^ 2 := by exact_mod_cast h
  have ev := (sum_iff h3 (by exact_mod_cast hn.ne')).mp ⟨_, _, h'⟩
  rw [Padic.valuation_natCast] at ev
  exact_mod_cast ev

/-- The claim `m10`. -/
theorem certificate :
    -- `p = 1` modulo 4: every number
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ b : ℚ_[p], ∃ x y : ℚ_[p], b = x ^ 2 + y ^ 2) ∧
    -- `p = 3` modulo 4: the numbers with an even exponent of `p`
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → ∀ b : ℚ_[p], b ≠ 0 →
      ((∃ x y : ℚ_[p], b = x ^ 2 + y ^ 2) ↔ Even b.valuation)) ∧
    -- positive integers that are sums of two rational squares
    (∀ n : ℕ, 0 < n → (∃ x y : ℚ, (n : ℚ) = x ^ 2 + y ^ 2) →
      ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (multiplicity p n)) ∧
    -- 33 is not such a sum
    ¬ ∃ x y : ℚ, 33 = x ^ 2 + y ^ 2 := by
  refine ⟨fun p _ h b => all_sums h b, fun p _ h b hb => sum_iff h hb,
    fun n hn h p hp h3 => integers hn h p hp h3, fun h => ?_⟩
  have ev := integers (n := 33) (by norm_num) (by exact_mod_cast h) 3 Nat.prime_three rfl
  have one : multiplicity 3 33 = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  rw [one] at ev
  exact absurd ev (by decide)

end Arche.Developments.EverySecondNumber.Claim10
