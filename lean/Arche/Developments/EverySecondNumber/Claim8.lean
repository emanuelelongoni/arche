import Arche.Lessons.QuadraticForms.TwoAdic

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim8

open Arche.Lessons.QuadraticForms Shared OddPrimes PadicInt

/-!
Certificate for the claim `m8` of `dev.nt.quadratic.formulas.every-second-number`: the example
`z ^ 2 = 2 x ^ 2 + 3 y ^ 2` at all places, in the section "Only a few values".
-/

/-- The equation `z ^ 2 = 2 x ^ 2 + 3 y ^ 2` has a solution other than zero in the field `K`. -/
def HasSolution (K : Type*) [Field K] : Prop :=
  ∃ x y z : K, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = 2 * x ^ 2 + 3 * y ^ 2

/-- In the real numbers there is a solution, because 2 is a square. -/
theorem real_solution : HasSolution ℝ :=
  ⟨1, 0, √2, by simp, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- At a prime other than 2 and 3 both coefficients are units. -/
theorem other_primes (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h3 : p ≠ 3) :
    HasSolution ℚ_[p] := by
  have unit (q : ℕ) (hq : q.Prime) (h : p ≠ q) : IsUnit (q : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out hq).mpr h
  have s := hilb_one.mp (units h2 (unit 2 Nat.prime_two h2) (unit 3 Nat.prime_three h3))
  simp only [Nat.cast_ofNat] at s
  exact s

/-- At 3 there is none, because 2 is not a square modulo 3. -/
theorem none_at_three : ¬ HasSolution ℚ_[3] := by
  have hu : IsUnit (2 : ℤ_[3]) := by
    rw [Arche.Lessons.Padic.Squares.unitRed, map_ofNat]; decide
  have l : leg (2 : ℤ_[3]) = -1 := by
    refine Int.units_ne_iff_eq_neg.mp fun h => ?_
    rw [leg_one, map_ofNat] at h
    revert h; decide
  have s := primeUnit (p := 3) (by decide) hu
  rw [l, swap, hilb_neg] at s
  intro h
  exact s h

/-- At 2 there is none: 3 leaves the remainder 3 modulo 8. -/
theorem none_at_two : ¬ HasSolution ℚ_[2] := by
  have r3 : TwoAdic.r (3 : ℤ_[2]) = 3 := map_ofNat _ 3
  have hu : IsUnit (3 : ℤ_[2]) := TwoAdic.rUnit.mpr (.inr (.inl r3))
  have o : TwoAdic.omega (3 : ℤ_[2]) = 1 := by
    rw [TwoAdic.omegaVal, r3]; decide
  have s := TwoAdic.twoUnit hu
  rw [o, zpow_one, hilb_neg] at s
  intro h
  exact s h

/-- The claim `m8`. -/
theorem certificate :
    HasSolution ℝ ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 3 → HasSolution ℚ_[p]) ∧
    ¬ HasSolution ℚ_[2] ∧ ¬ HasSolution ℚ_[3] :=
  ⟨real_solution, other_primes, none_at_two, none_at_three⟩

end Arche.Developments.EverySecondNumber.Claim8
