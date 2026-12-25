import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring

set_option autoImplicit false

open MeasureTheory intervalIntegral

namespace Arche.Developments.PackOfCards.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.series.stirling.pack-of-cards`, stated in the section
"A smoother and smoother saw".
-/

/-- The first function. -/
noncomputable def b1 (x : ℝ) : ℝ := x - 1 / 2

/-- The second function. -/
noncomputable def b2 (x : ℝ) : ℝ := x ^ 2 / 2 - x / 2 + 1 / 12

/-- The third function. -/
noncomputable def b3 (x : ℝ) : ℝ := x ^ 3 / 6 - x ^ 2 / 4 + x / 12

lemma d1 (x : ℝ) : HasDerivAt b1 1 x := (hasDerivAt_id' x).sub_const _

lemma d2 (x : ℝ) : HasDerivAt b2 (b1 x) x := by
  refine ((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id' x).div_const 2)).add_const
    (1 / 12)).congr_deriv ?_
  norm_num [b1]

lemma d3 (x : ℝ) : HasDerivAt b3 (b2 x) x := by
  refine ((((hasDerivAt_pow 3 x).div_const 6).sub ((hasDerivAt_pow 2 x).div_const 4)).add
    ((hasDerivAt_id' x).div_const 12)).congr_deriv ?_
  norm_num [b2]
  ring

lemma d4 (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 / 24 - x ^ 3 / 12 + x ^ 2 / 24) (b3 x) x := by
  refine ((((hasDerivAt_pow 4 x).div_const 24).sub ((hasDerivAt_pow 3 x).div_const 12)).add
    ((hasDerivAt_pow 2 x).div_const 24)).congr_deriv ?_
  norm_num [b3]
  ring

lemma c1 : Continuous b1 := by unfold b1; fun_prop
lemma c2 : Continuous b2 := by unfold b2; fun_prop
lemma c3 : Continuous b3 := by unfold b3; fun_prop

/-- The change of a function is the integral of its slope. -/
lemma change {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (c : Continuous f') :
    ∫ x in (0 : ℝ)..1, f' x = f 1 - f 0 :=
  integral_eq_sub_of_hasDerivAt (fun x _ => h x) (c.intervalIntegrable _ _)

/-- The claim `m7`. -/
theorem certificate :
    -- each has the one before as its slope
    (∀ x, HasDerivAt b1 1 x) ∧ (∀ x, HasDerivAt b2 (b1 x) x) ∧ (∀ x, HasDerivAt b3 (b2 x) x) ∧
    -- each has the average 0
    ((∫ x in (0 : ℝ)..1, b1 x) = 0 ∧ (∫ x in (0 : ℝ)..1, b2 x) = 0 ∧
      (∫ x in (0 : ℝ)..1, b3 x) = 0) ∧
    -- the values at the ends
    (b2 0 = 1 / 12 ∧ b2 1 = 1 / 12 ∧ b3 0 = 0 ∧ b3 1 = 0) ∧
    -- a polynomial whose slope has the average 0 has the same value at 0 and at 1
    (∀ P : Polynomial ℝ, (∫ x in (0 : ℝ)..1, P.derivative.eval x) = 0 → P.eval 0 = P.eval 1) ∧
    -- the sum of the cubes
    (∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 =
        (n : ℝ) ^ 4 / 4 + (n : ℝ) ^ 3 / 2 + 3 * (n : ℝ) ^ 2 / 12 ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 = (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) ^ 2) := by
  refine ⟨d1, d2, d3, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [change d2 c1]; norm_num [b2]
  · rw [change d3 c2]; norm_num [b3]
  · rw [change d4 c3]; norm_num
  · norm_num [b2, b3]
  · intro P h
    rw [change (fun x => P.hasDerivAt x) (by fun_prop)] at h
    linarith
  · intro n
    have a : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = n * (n + 1) / 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have b : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3 =
        (n : ℝ) ^ 4 / 4 + (n : ℝ) ^ 3 / 2 + 3 * (n : ℝ) ^ 2 / 12 := by
      clear a
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    refine ⟨b, ?_⟩
    rw [a, b]
    ring

end Arche.Developments.PackOfCards.Claim7
