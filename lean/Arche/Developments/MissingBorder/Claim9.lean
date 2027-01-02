import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"What else follows", under "What rises under a ceiling comes to rest".
-/

open Filter Topology

/-- The calculator: `x 0 = √2`, then always add 2 and press the root key. -/
noncomputable def x : ℕ → ℝ
  | 0 => √2
  | n + 1 => √(2 + x n)

/-- The other rule: begin with 1, then always double and add 1. -/
def y : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * y n + 1

theorem y_eq (n : ℕ) : y n = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num [y]
  | succ n ih => rw [y, ih]; ring

theorem unbounded (B : ℝ) : ∃ n, B < y n := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (B + 1) (one_lt_two : (1 : ℝ) < 2)
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two n.le_succ
  exact ⟨n, by rw [y_eq]; linarith⟩

/-- Bounds for a root from bounds for the number below it. -/
theorem root {t u v lo hi : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) (h0 : 0 ≤ hi)
    (a : lo ^ 2 ≤ 2 + u) (b : 2 + v ≤ hi ^ 2) : lo ≤ √(2 + t) ∧ √(2 + t) ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨h0, by linarith⟩⟩

/-- The claim `m9`. The terms are counted from 0 here, so `x 0` is the first. -/
theorem certificate :
    -- the first four exact terms, compared with the numbers that the calculator shows
    (|x 0 - 1.4142| < 0.00005 ∧ |x 1 - 1.8478| < 0.00005 ∧ |x 2 - 1.9616| < 0.00005 ∧
      |x 3 - 1.9904| < 0.00005) ∧
    -- the equation of the other rule has the solution -1 only
    (∀ s : ℝ, s = 2 * s + 1 ↔ s = -1) ∧
    -- its terms
    (y 0 = 1 ∧ y 1 = 3 ∧ y 2 = 7 ∧ y 3 = 15) ∧ (∀ n, y n = 2 ^ (n + 1) - 1) ∧
    -- they are unbounded, so the sequence does not converge
    (∀ B : ℝ, ∃ n, B < y n) ∧ ¬ ∃ s, Tendsto y atTop (𝓝 s) := by
  refine ⟨?_, fun s => ⟨fun h => by linarith, fun h => by linarith⟩, ?_, y_eq, unbounded, ?_⟩
  · have a0 : (1.41421 : ℝ) ≤ x 0 ∧ x 0 ≤ 1.41422 :=
      ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
    have a1 : (1.84775 : ℝ) < x 1 ∧ x 1 < 1.84777 := by
      have := root (lo := 1.847755) (hi := 1.847765) a0.1 a0.2 (by norm_num)
        (by norm_num) (by norm_num)
      exact ⟨by simp only [x] at *; linarith, by simp only [x] at *; linarith⟩
    have a2 : (1.96156 : ℝ) ≤ x 2 ∧ x 2 ≤ 1.96158 :=
      root a1.1.le a1.2.le (by norm_num) (by norm_num) (by norm_num)
    have a3 : (1.99036 : ℝ) ≤ x 3 ∧ x 3 ≤ 1.99038 :=
      root a2.1 a2.2 (by norm_num) (by norm_num) (by norm_num)
    simp only [abs_lt]
    norm_num at a0 a1 a2 a3 ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · norm_num [y]
  · rintro ⟨s, h⟩
    obtain ⟨B, hB⟩ := h.bddAbove_range
    obtain ⟨n, hn⟩ := unbounded B
    exact absurd (hB ⟨n, rfl⟩) (not_le.2 hn)

end Arche.Developments.MissingBorder.Claim9
