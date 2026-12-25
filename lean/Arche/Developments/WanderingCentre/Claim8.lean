import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Arche.Lessons.Derivatives.Taylor

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.deriv.taylor.wandering-centre`, stated in the problem
"Is e a fraction?". The proof is that of the page.
-/

namespace Arche.Developments.WanderingCentre.Claim8

open Real Finset Nat

/-- The formula from which the problem starts. -/
lemma start (n : ℕ) : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
    exp 1 = ∑ k ∈ range (n + 1), 1 / (k ! : ℝ) + exp ξ / (n + 1)! := by
  obtain ⟨u, -, hu, e⟩ := (Arche.Lessons.Derivatives.Taylor.examples.2.2.2.2 1).1 n
  have := hu one_ne_zero
  rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at this
  refine ⟨u, this, ?_⟩
  simp only [one_pow, mul_one] at e
  linarith

/-- What is left after the multiplication by `n!`. -/
lemma rest (n : ℕ) : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
    n ! * (exp 1 - ∑ k ∈ range (n + 1), 1 / (k ! : ℝ)) = exp ξ / (n + 1) := by
  obtain ⟨ξ, hξ, e⟩ := start n
  refine ⟨ξ, hξ, ?_⟩
  rw [sub_eq_iff_eq_add'.mpr e, Nat.factorial_succ]
  push_cast
  field_simp

lemma rest_bounds (n : ℕ) : 0 < n ! * (exp 1 - ∑ k ∈ range (n + 1), 1 / (k ! : ℝ)) ∧
    n ! * (exp 1 - ∑ k ∈ range (n + 1), 1 / (k ! : ℝ)) < 3 / (n + 1) := by
  obtain ⟨ξ, hξ, e⟩ := rest n
  rw [e]
  refine ⟨by positivity, ?_⟩
  gcongr
  exact (exp_lt_exp.mpr hξ.2).trans exp_one_lt_three

/-- The terms up to `1/n!` become whole numbers. -/
lemma whole (n : ℕ) : ∃ z : ℤ, n ! * ∑ k ∈ range (n + 1), 1 / (k ! : ℝ) = z := by
  refine ⟨∑ k ∈ range (n + 1), ((n ! / k ! : ℕ) : ℤ), ?_⟩
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hk))
    (by positivity), mul_one_div]

lemma halves (n : ℕ) : ∑ k ∈ range (n + 1), 1 / (2 : ℝ) ^ k = 2 - 1 / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring

/-- The claim `m8`. -/
theorem certificate :
    -- `e` is no fraction
    Irrational (exp 1) ∧
    -- what is left after the multiplication by `n!` is positive and less than `3/(n+1) ≤ 1`
    (∀ n : ℕ, 2 ≤ n → 0 < n ! * (exp 1 - ∑ k ∈ range (n + 1), 1 / (k ! : ℝ)) ∧
      n ! * (exp 1 - ∑ k ∈ range (n + 1), 1 / (k ! : ℝ)) < 3 / (n + 1) ∧
      3 / ((n : ℝ) + 1) ≤ 1) ∧
    -- the terms up to `1/n!` become whole numbers
    (∀ n : ℕ, ∃ z : ℤ, n ! * ∑ k ∈ range (n + 1), 1 / (k ! : ℝ) = z) ∧
    -- for the halves the sum is 2, and what is left after the multiplication by `2^n` is 1
    (HasSum (fun k : ℕ => 1 / (2 : ℝ) ^ k) 2 ∧
      ∀ n : ℕ, 2 ^ n * (∑' k : ℕ, 1 / (2 : ℝ) ^ k - ∑ k ∈ range (n + 1), 1 / (2 : ℝ) ^ k) = 1) := by
  have small (n : ℕ) (hn : 2 ≤ n) : 3 / ((n : ℝ) + 1) ≤ 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    linarith
  have two : HasSum (fun k : ℕ => 1 / (2 : ℝ) ^ k) 2 := by
    simpa only [one_div, inv_pow] using hasSum_geometric_two
  refine ⟨?_, fun n hn => ⟨(rest_bounds n).1, (rest_bounds n).2, small n hn⟩, whole, two,
    fun n => ?_⟩
  · rintro ⟨r, hr⟩
    -- `e = p/q`, and `n` is at least `q` and at least 2
    let n := max r.den 2
    obtain ⟨z, hz⟩ := whole n
    obtain ⟨w, hw⟩ : r.den ∣ n ! := Nat.dvd_factorial r.den_pos (le_max_left _ _)
    have left : (n ! : ℝ) * exp 1 = ((w * r.num : ℤ) : ℝ) := by
      have q : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
      rw [← hr, hw, Rat.cast_def]
      push_cast
      field_simp
    -- a whole number that is positive and less than 1
    obtain ⟨pos, lt⟩ := rest_bounds n
    have one := lt.trans_le (small n (le_max_right _ _))
    rw [mul_sub, left, hz, ← Int.cast_sub] at pos one
    have p : 0 < (w * r.num : ℤ) - z := by exact_mod_cast pos
    have o : (w * r.num : ℤ) - z < 1 := by exact_mod_cast one
    omega
  · rw [two.tsum_eq, halves]
    field_simp
    ring

end Arche.Developments.WanderingCentre.Claim8
