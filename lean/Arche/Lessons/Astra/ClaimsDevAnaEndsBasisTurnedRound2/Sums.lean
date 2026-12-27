import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Sums

open Real

private theorem basel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) (π^2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

/-- Subtract the even terms of the Basel sum. -/
private theorem odd : HasSum (fun n : ℕ => 1 / (2 * (n : ℝ) + 1)^2) (π^2 / 8) := by
  let f (n : ℕ) := 1 / (n : ℝ)^2
  have he : HasSum (fun k => f (2*k)) (π^2 / 6 / 4) := by
    refine (hasSum_zeta_two.div_const 4).congr_fun fun k => ?_
    simp only [f, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have ho : Summable (fun k => f (2*k+1)) :=
    hasSum_zeta_two.summable.comp_injective (i := fun k : ℕ => 2*k+1)
      (by intro a b e; dsimp at e; omega)
  have h := (HasSum.even_add_odd (f := f) he ho.hasSum).unique hasSum_zeta_two
  have hs : (∑' k, f (2*k+1)) = π^2 / 8 := by linarith
  rw [← hs]
  simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    ho.hasSum

private theorem mixed :
    HasSum (fun n : ℕ => 1 / ((((n:ℝ)+1/2) * π)^2)) (1/2) := by
  convert odd.mul_left (4 / π^2) using 1
  · funext n
    field_simp
    ring
  · field_simp
    ring

theorem odd_squares :
    HasSum (fun n : ℕ => 1 / (2 * (n : ℝ) + 1)^2) (π^2 / 8) ∧
    HasSum (fun n : ℕ => 1 / ((((n:ℝ)+1/2) * π)^2)) (∫ x in (0:ℝ)..1, x) ∧
    (∫ x in (0:ℝ)..1, x) = 1 / 2 := by
  have h : (∫ x in (0:ℝ)..1, x) = 1 / 2 := by rw [integral_id]; norm_num
  exact ⟨odd, h.symm ▸ mixed, h⟩

def diagonals : Prop :=
  (∫ x in (0:ℝ)..1, x * (1 - x) / 4) = 1 / 24 ∧
  (∫ x in (0:ℝ)..2, x * (2 - x) / 2) = 2 / 3 ∧
  (∫ x in (0:ℝ)..1, x) = 1 / 2

private theorem diag (a p : ℝ) :
    (∫ x in (0:ℝ)..a, x * (a - x) / p) = (a * (a^2 / 2) - a^3 / 3) / p := by
  rw [show (fun x => x * (a - x) / p) = (fun x => (a * x - x^2) / p) by funext x; ring,
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      (by exact (by fun_prop : Continuous (fun x : ℝ => a * x)).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num

theorem other_strings :
    HasSum (fun n : ℕ => 1 / (4 * (((n:ℝ)+1) * π)^2)) (1/24) ∧
    HasSum (fun n : ℕ => 1 / ((((n:ℝ)+1) * π / 2)^2)) (2/3) ∧
    HasSum (fun n : ℕ => 1 / ((((n:ℝ)+1/2) * π)^2)) (1/2) ∧ diagonals := by
  refine ⟨?_, ?_, mixed, ?_⟩
  · convert basel.div_const (4 * π^2) using 1
    · funext n
      field_simp
    · field_simp
      ring
  · convert basel.mul_left (4 / π^2) using 1
    · funext n
      field_simp
      ring
    · field_simp
      ring
  · unfold diagonals
    rw [diag, diag, integral_id]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound2.Sums
