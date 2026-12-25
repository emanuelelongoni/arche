import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Arche.Developments.WanderingCentre.Basic
import Arche.Lessons.Derivatives.Taylor

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.deriv.taylor.wandering-centre`, stated in the section
"When the polynomials never arrive".
-/

namespace Arche.Developments.WanderingCentre.Claim5

open Filter Topology Real Nat

/-- If one number bounds all derivatives between 0 and `x`, the errors go to 0. -/
lemma errors {f : ℝ → ℝ} (hf : ∀ k, Differentiable ℝ (iteratedDeriv k f)) {x C : ℝ}
    (hC : ∀ t ∈ Set.uIcc 0 x, ∀ k, |iteratedDeriv k f t| ≤ C) :
    Tendsto (fun n => f x - taylorPoly f n 0 x) atTop (𝓝 0) := by
  have := (Arche.Lessons.Derivatives.Taylor.errorCriterion (fun k => iteratedDeriv k f) 0 x
    fun t _ k => by simpa only [iteratedDeriv_succ] using (hf k t).hasDerivAt).2 ⟨C, hC⟩
  simpa only [Arche.Lessons.Derivatives.Taylor.poly, taylorPoly, iteratedDeriv_zero] using this

/-- The claim `m5`. -/
theorem certificate (x : ℝ) :
    -- `n!` wins against every power: from one step to the next the size of `x^n/n!` has the factor
    -- `|x|/(n+1)`, from some step on this is less than 1/2, and `x^n/n!` goes to 0
    ((∀ n : ℕ, |x| ^ (n + 1) / (n + 1)! = |x| / (n + 1) * (|x| ^ n / n !)) ∧
      (∀ᶠ n : ℕ in atTop, |x| / (n + 1) < 1 / 2) ∧
      Tendsto (fun n : ℕ => x ^ n / n !) atTop (𝓝 0)) ∧
    -- the errors of the Taylor polynomials at 0 go to 0
    Tendsto (fun n => sin x - taylorPoly sin n 0 x) atTop (𝓝 0) ∧
    Tendsto (fun n => exp x - taylorPoly exp n 0 x) atTop (𝓝 0) ∧
    -- so the polynomials arrive, and the functions are the sums of their series
    Tendsto (fun n => taylorPoly sin n 0 x) atTop (𝓝 (sin x)) ∧
    Tendsto (fun n => taylorPoly exp n 0 x) atTop (𝓝 (exp x)) ∧
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / (2 * n + 1)!) (sin x) ∧
    HasSum (fun n : ℕ => x ^ n / n !) (exp x) := by
  have s : Tendsto (fun n => sin x - taylorPoly sin n 0 x) atTop (𝓝 0) :=
    errors differentiable_iteratedDeriv_sin fun t _ k => abs_iteratedDeriv_sin_le_one k t
  have itexp (k : ℕ) : iteratedDeriv k exp = exp := by simp [iteratedDeriv_eq_iterate]
  have e : Tendsto (fun n => exp x - taylorPoly exp n 0 x) atTop (𝓝 0) := by
    refine errors (C := exp (max 0 x)) (fun k => by rw [itexp]; exact differentiable_exp)
      fun t ht k => ?_
    rw [itexp, abs_of_pos (exp_pos t)]
    exact exp_le_exp.mpr ht.2
  refine ⟨⟨fun n => ?_, ?_, ?_⟩, s, e, ?_, ?_, hasSum_sin x,
    (Arche.Lessons.Derivatives.Taylor.examples.2.2.2.2 x).2⟩
  · rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · exact FloorSemiring.tendsto_pow_div_factorial_atTop x
  · simpa using s.const_sub (sin x)
  · simpa using e.const_sub (exp x)

end Arche.Developments.WanderingCentre.Claim5
