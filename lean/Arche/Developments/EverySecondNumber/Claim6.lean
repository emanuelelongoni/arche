import Arche.Lessons.QuadraticForms.Formulas

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim6

open Arche.Lessons.QuadraticForms Shared OddPrimes

/-!
Certificate for the claim `m6` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
section "The numbers that can be reached" for odd primes. The exponent of `p` in a p-adic number other
than zero is its `valuation`.
-/

/-- The set of all `z ^ 2 - a x ^ 2` with `z` and `x` not both zero. -/
def Reached {K : Type*} [Field K] (a : K) : Set K :=
  {b | ∃ z x : K, (z, x) ≠ (0, 0) ∧ b = z ^ 2 - a * x ^ 2}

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

/-- The claim `m6`. -/
theorem certificate (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (e : ℤ_[p]) (he : IsUnit e)
    (sq : ¬ IsSquare e) :
    Reached (e : ℚ_[p]) = {b : ℚ_[p] | b ≠ 0 ∧ Even b.valuation} := by
  ext b
  constructor
  · rintro ⟨z, x, ne, h⟩
    have hb : b ≠ 0 := by
      rintro rfl
      have hx : x ≠ 0 := by
        rintro rfl
        apply ne
        have : z = 0 := by simpa using h.symm
        rw [this]
      refine sq ((Arche.Lessons.Padic.Squares.integralSquare e he).mp ⟨z / x, ?_⟩)
      field_simp
      linear_combination h
    exact ⟨hb, (reached_iff h2 he sq hb).mp ⟨z, x, h⟩⟩
  · rintro ⟨hb, ev⟩
    obtain ⟨z, x, h⟩ := (reached_iff h2 he sq hb).mpr ev
    refine ⟨z, x, ?_, h⟩
    intro k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    exact hb (by simpa using h)

end Arche.Developments.EverySecondNumber.Claim6
