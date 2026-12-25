import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.operators.bounded.hairs-breadth`, stated in the opening.
-/

open Polynomial Set MeasureTheory

/-- The polynomial `s xⁿ/n` of the text. -/
noncomputable def hair (s : ℝ) (n : ℕ) : ℝ[X] := C (s / n) * X ^ n

/-- It is nowhere larger than `|s|/n` on `[0,1]`. -/
theorem hair_le (s : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(hair s n).eval x| ≤ |s| / n := by
  simp only [hair, eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_div, Nat.abs_cast, abs_pow,
    abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2)

/-- Its slope at `1` is `s`. -/
theorem hair_slope (s : ℝ) {n : ℕ} (hn : 1 ≤ n) : (derivative (hair s n)).eval 1 = s := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [hair, derivative_X_pow, this]

/-- A small polynomial with the slope `s` at the end. -/
theorem exists_hair {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ h : ℝ[X], (∀ x ∈ Icc (0 : ℝ) 1, |h.eval x| ≤ ε) ∧ (derivative h).eval 1 = s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / ε)
  have pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine ⟨hair s n, fun x hx => (hair_le s n hx).trans ?_, hair_slope s (by exact_mod_cast pos)⟩
  rw [div_lt_iff₀ hε] at hn
  rw [div_le_iff₀ pos]
  linarith

/-- The claim `m1`. -/
theorem certificate :
    -- `xⁿ/n` is nowhere larger than `1/n`, and has the slope 1 at the end
    (∀ n : ℕ, 1 ≤ n → (∀ x ∈ Icc (0 : ℝ) 1, |(hair 1 n).eval x| ≤ 1 / n) ∧
      (derivative (hair 1 n)).eval 1 = 1) ∧
    -- a polynomial as small as one likes with any slope at the end
    (∀ ε > 0, ∀ s : ℝ, ∃ h : ℝ[X],
      (∀ x ∈ Icc (0 : ℝ) 1, |h.eval x| ≤ ε) ∧ (derivative h).eval 1 = s) ∧
    -- so within `ε` of every polynomial there is one with any slope at the end
    (∀ (p : ℝ[X]), ∀ ε > 0, ∀ s : ℝ, ∃ q : ℝ[X],
      (∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - q.eval x| ≤ ε) ∧ (derivative q).eval 1 = s) ∧
    -- and the same for every function that has a slope at the end
    (∀ (f : ℝ → ℝ) (d : ℝ), HasDerivWithinAt f d (Icc 0 1) 1 → ∀ ε > 0, ∀ s : ℝ, ∃ g : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ ε) ∧ HasDerivWithinAt g s (Icc 0 1) 1) ∧
    -- the height at the end and the area change by `ε` at most
    (∀ (f g : ℝ → ℝ) (ε : ℝ), ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ ε) →
      |f 1 - g 1| ≤ ε ∧ |(∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x| ≤ ε) := by
  refine ⟨fun n hn => ⟨fun x hx => by simpa using hair_le 1 n hx, hair_slope 1 hn⟩,
    fun ε hε s => exists_hair hε s, fun p ε hε s => ?_, fun f d hf ε hε s => ?_,
    fun f g ε hf hg h => ⟨h 1 (right_mem_Icc.2 zero_le_one), ?_⟩⟩
  · obtain ⟨h, h1, h2⟩ := exists_hair hε (s - (derivative p).eval 1)
    exact ⟨p + h, fun x hx => by simpa using h1 x hx, by simp [h2]⟩
  · obtain ⟨h, h1, h2⟩ := exists_hair hε (s - d)
    refine ⟨fun x => f x + h.eval x, fun x hx => by simpa using h1 x hx, ?_⟩
    have := hf.add (h.hasDerivAt 1).hasDerivWithinAt
    rw [h2, add_sub_cancel] at this
    exact this
  · rw [← uIcc_of_le zero_le_one] at hf hg
    rw [← intervalIntegral.integral_sub hf.intervalIntegrable hg.intervalIntegrable]
    have : ‖∫ x in (0 : ℝ)..1, (f x - g x)‖ ≤ ε * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        exact h x ⟨hx.1.le, hx.2⟩
    simpa using this

end Arche.Developments.HairsBreadth.Claim1
