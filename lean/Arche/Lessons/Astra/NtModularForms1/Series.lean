import Arche.Lessons.Astra.NtModularForms1.Shared

namespace Arche.Lessons.Astra.NtModularForms1.Series

open Complex Arche.Lessons.ModularForms
open FourSquaresTheta (r4)
open FourSquaresEisenstein Shared
open scoped Real

lemma r4_zero : r4 0 = 1 := by
  have eq : {v : ℤ × ℤ × ℤ × ℤ | v.1^2 + v.2.1^2 + v.2.2.1^2 + v.2.2.2^2 = ((0 : ℕ) : ℤ)} =
      {(0, 0, 0, 0)} := by
    ext ⟨a, b, c, d⟩
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      have := sq_nonneg a
      have := sq_nonneg b
      have := sq_nonneg c
      have := sq_nonneg d
      exact ⟨sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega),
        sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      norm_num
  rw [r4, eq, Set.ncard_singleton]

lemma r4_odd (n : ℕ) (hn : Odd n) : (r4 n : ℂ) = 8 * (sigma n : ℂ) := by
  have h := Nat.odd_iff.mp hn
  have hf : n.divisors.filter (fun d => ¬ 4 ∣ d) = n.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd h4
    have := dvd_trans h4 (Nat.mem_divisors.mp hd).1
    omega
  rw [FourSquares.fourSquares n (by omega), hf, sigma]
  push_cast
  rfl

theorem seriesV {z : ℂ} (h : 0 < z.im) :
    HasSum (fun n : ℕ => (r4 n : ℂ) * cexp (π*I*z)^n) (V z) := by
  rw [V, FourSquaresQuotient.E_eq h]
  exact FourSquaresTheta.θ_four h

theorem seriesW {z : ℂ} (h : 0 < z.im) :
    HasSum (fun n : ℕ => (-1 : ℂ)^n * (r4 n : ℂ) * cexp (π*I*z)^n) (W z) := by
  have hv := seriesV (z := z+1) (by simpa using h)
  refine hv.congr_fun fun n => ?_
  rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_pow]
  ring

theorem seriesU {z : ℂ} (h : 0 < z.im) :
    HasSum (fun n : ℕ => (if Odd n then 16 * (sigma n : ℂ) else 0) * cexp (π*I*z)^n) (U z) := by
  refine ((seriesV h).sub (seriesW h)).congr_fun fun n => ?_
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), he.neg_one_pow]
    ring
  · rw [ite_eq_left ho, ho.neg_one_pow, r4_odd n ho]
    ring

theorem shift {z : ℂ} (h : 0 < z.im) :
    U (z+1) = -U z ∧ V (z+1) = W z ∧ W (z+1) = V z := by
  have hw : W (z+1) = V z := by
    rw [W, show z+1+1 = z+2 by ring]
    exact (transforms z h).1
  refine ⟨?_, rfl, hw⟩
  rw [U, hw, U, W]
  ring

/-- The difference in the cusp formula retains exactly the odd coefficients. -/
lemma difference_eq {z : ℂ} : F (z/2) - F ((z-1)/2) = -3 * U z := by
  unfold U W V E
  rw [show 2*(z+1) = 2*z+2 by ring, shift2, show (z+1)/2 = (z-1)/2+1 by ring, period]
  ring

theorem invs {z : ℂ} (h : 0 < z.im) :
    U (-1/z) = -z^2*W z ∧ V (-1/z) = -z^2*V z ∧ W (-1/z) = -z^2*U z := by
  have hv : V (-1/z) = -z^2*V z := (transforms z h).2
  have hw : W (-1/z) = -z^2*U z := by
    have hc := cusp z h
    rw [difference_eq] at hc
    rw [W, V, show -1/z+1 = 1-1/z by ring]
    linear_combination hc / 3
  refine ⟨?_, hv, hw⟩
  rw [U, hv, hw, U]
  ring

end Arche.Lessons.Astra.NtModularForms1.Series
