import Arche.Lessons.QuadraticForms.OddPrimes

set_option autoImplicit false

namespace Arche.Developments.EverySecondNumber.Claim2

open Arche.Lessons.QuadraticForms Polynomial

/-!
Certificate for the claim `m2` of `dev.nt.quadratic.formulas.every-second-number`, stated in the
section "Three times three": the count of remainders and what follows from it.
-/

/-- Modulo an odd prime a square `z ^ 2` and a number `a + b y ^ 2` agree. Mathlib's lemma on two
polynomials of degree two contains the count of the two lists. -/
theorem modulo_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (a : ℤ) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    ∃ y z : ℤ, z ^ 2 ≡ a + b * y ^ 2 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have nb : -(b : ZMod p) ≠ 0 :=
    neg_ne_zero.mpr fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  obtain ⟨z, y, h⟩ := FiniteField.exists_root_sum_quadratic (R := ZMod p)
    (f := X ^ 2) (g := C (-(b : ZMod p)) * X ^ 2 + C 0 * X + C (-(a : ZMod p)))
    (degree_X_pow 2) (degree_quadratic nb)
    (by rw [ZMod.card]; exact hp.eq_two_or_odd.resolve_left h2)
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨y, z, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at h
  push_cast
  linear_combination h

/-- The claim `m2`. -/
theorem certificate (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    -- integers `a`, `b` not divisible by `p`: a solution modulo `p` with `x = 1`
    (∀ a b : ℤ, ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b → ∃ y z : ℤ, z ^ 2 ≡ a + b * y ^ 2 [ZMOD p]) ∧
    -- units `a`, `b` of the p-adic integers: a solution other than zero in the p-adic numbers
    (∀ a b : ℤ_[p], IsUnit a → IsUnit b → ∃ x y z : ℚ_[p], (x, y, z) ≠ (0, 0, 0) ∧
      z ^ 2 = a * x ^ 2 + b * y ^ 2) :=
  ⟨fun a _ _ hb => modulo_prime Fact.out h2 a hb,
    fun _ _ ha hb => Shared.hilb_one.mp (OddPrimes.units h2 ha hb)⟩

end Arche.Developments.EverySecondNumber.Claim2
