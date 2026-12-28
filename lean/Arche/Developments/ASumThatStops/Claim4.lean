import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.paths.a-sum-that-stops`, stated under
"More room".
-/

open PowerSeries in
/-- The series with the coefficients `c 0, c 1, …` is the inverse of `1 - x - x²` over the integers
exactly if `c 0 = c 1 = 1` and each further coefficient is the sum of the two before it. -/
theorem inverse_iff (c : ℕ → ℤ) : (1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c = 1 ↔
    c 0 = 1 ∧ c 1 = 1 ∧ ∀ n, c (n + 2) = c (n + 1) + c n := by
  have e0 : coeff 0 ((1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c) = c 0 := by
    simp
  have e1 : coeff 1 ((1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c) = c 1 - c 0 := by
    rw [sub_mul, sub_mul, one_mul, sq, mul_assoc, map_sub, map_sub, coeff_succ_X_mul,
      coeff_succ_X_mul]
    simp
  have e2 : ∀ n, coeff (n + 2) ((1 - X - X ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c) =
      c (n + 2) - c (n + 1) - c n := fun n => by
    rw [sub_mul, sub_mul, one_mul, sq, mul_assoc, map_sub, map_sub, coeff_succ_X_mul,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mk]
  constructor
  · intro h
    rw [h] at e0 e1 e2
    have h0 : c 0 = 1 := by simpa using e0.symm
    refine ⟨h0, ?_, fun n => ?_⟩
    · have : (0 : ℤ) = c 1 - c 0 := by simpa [coeff_one] using e1
      omega
    · have : (0 : ℤ) = c (n + 2) - c (n + 1) - c n := by simpa [coeff_one] using e2 n
      omega
  · rintro ⟨h0, h1, h2⟩
    ext n
    rcases n with _ | _ | n
    · rw [e0, h0]; simp
    · rw [e1, h0, h1]; simp [coeff_one]
    · rw [e2, h2]; simp [coeff_one]

/-- The claim `m4`. `PowerSeries.mk c` is the power series with the coefficients `c 0, c 1, …`. The
last part says which sequence of coefficients the inverse of `1 - x - x²` has, and that there is
such an inverse. -/
theorem certificate :
    (¬ IsUnit (1 - Polynomial.X : Polynomial ℝ) ∧
      ∀ k : ℕ, (Polynomial.X : Polynomial ℝ) ^ k ≠ 0) ∧
    (∀ (R : Type*) [CommRing R],
      (1 - PowerSeries.X : PowerSeries R) * PowerSeries.mk (fun _ => 1) = 1) ∧
    (∀ (R : Type*) [CommRing R] (g : PowerSeries R), PowerSeries.constantCoeff g = 0 →
      ∀ k n : ℕ, n < k → PowerSeries.coeff n (g ^ k) = 0) ∧
    (IsUnit (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) ∧
      ∀ c : ℕ → ℤ, (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) * PowerSeries.mk c = 1 ↔
        c 0 = 1 ∧ c 1 = 1 ∧ ∀ n, c (n + 2) = c (n + 1) + c n) := by
  refine ⟨⟨fun h => ?_, fun k => pow_ne_zero k Polynomial.X_ne_zero⟩, fun R _ => ?_,
    fun R _ g hg k n hn => ?_, ?_, inverse_iff⟩
  · have h1 := h.map (Polynomial.evalRingHom (1 : ℝ))
    simp at h1
  · rw [mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one R
  · exact PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hg) k) n hn
  · exact .of_mul_eq_one _ ((inverse_iff fun n => (Nat.fib (n + 1) : ℤ)).2
      ⟨rfl, rfl, fun n => by
        rw [Nat.fib_add_two (n := n + 1)]
        push_cast
        ring⟩)

end Arche.Developments.ASumThatStops.Claim4
