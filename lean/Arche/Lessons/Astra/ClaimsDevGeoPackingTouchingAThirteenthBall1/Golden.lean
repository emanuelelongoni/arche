import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Tight
import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Golden

open Polynomial Arche.Lessons.Packing.Slices
open Arche.Lessons.Pde.MeanValue (E)
open scoped RealInnerProductSpace
open Shared
noncomputable section

def u : ℝ := 1 / Real.sqrt 5

def f : ℝ[X] := (X - C u) * (X + C u)^2 * (X + 1)

def c : ℕ → ℝ
  | 0 => 2/15 * (1+u)
  | 1 => 2/5 * (1+u)
  | 2 => 2/3 * (u + 23/35)
  | 3 => 2/5 * (1+u)
  | 4 => 8/35
  | _ => 0

lemma usq : u^2 = 1/5 := by
  rw [u, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

lemma pos : 0 < u := by unfold u; positivity

theorem coefficients (k : ℕ) (hk : k ≤ 4) : 0 < c k := by
  have := pos
  interval_cases k <;> norm_num [c] <;> positivity

lemma factor (t : ℝ) : f.eval t = (t^2 - 1/5) * (t^2 + (1+u)*t + u) := by
  simp only [f, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_sub]
  rw [← usq]
  ring

theorem expansion : f = ∑ k ∈ Finset.range (4 + 1), C (c k) * P k := by
  apply Polynomial.funext
  intro t
  rw [factor]
  norm_num [Finset.sum_range_succ, c, P]
  ring

lemma eq : f.eval 1 = 12 * c 0 := by
  rw [factor]
  norm_num [c]
  ring

lemma neg (t : ℝ) (h : -1 ≤ t) (k : t ≤ u) : f.eval t ≤ 0 := by
  simp only [f, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_sub]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) (sq_nonneg _)) (by linarith)

/-- In the equality case, products strictly below u could only be -u or -1.
This would make every row of the Gram matrix have negative sum. -/
theorem bound (x : Fin 12 → E 3) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ u ≤ ⟪x i, x j⟫ := by
  by_contra! h
  have upper : u < 1 := by nlinarith [usq]
  have zeros := Tight.tight le_rfl (s := u) (by linarith [pos]) upper x hx
    (fun i j ne => (h i j ne).le)
    (fun k (hk : k ≤ 4) => isP_P k (by omega))
    (coefficients 0 (by decide)) (fun k hk => (coefficients k hk).le) expansion neg
    (by simpa using eq)
  have entry (i j : Fin 12) (ne : i ≠ j) : ⟪x i, x j⟫ ≤ -u := by
    have e := zeros i j ne
    simp only [f, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_sub,
      mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at e
    rcases e with (e | e) | e <;> linarith [h i j ne]
  have row (i : Fin 12) : ∑ j, ⟪x i, x j⟫ < 0 := by
    calc
      _ ≤ ∑ j : Fin 12, ((if j = i then 1+u else 0) - u) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases e : j = i
        · simp [e, hx]
        · simpa [e] using entry i j (Ne.symm e)
      _ < 0 := by
        simp [Finset.sum_sub_distrib]
        nlinarith [usq, pos]
  have total : ∑ i, ∑ j, ⟪x i, x j⟫ < 0 :=
    Finset.sum_neg (fun i _ => row i) Finset.univ_nonempty
  simp only [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq] at total
  exact (sq_nonneg _).not_gt total

/-- m13, the sharp lower bound for the largest product of two different points. -/
theorem certificate :
    (∀ k ≤ 4, IsP 3 k (P k)) ∧
    f = ∑ k ∈ Finset.range (4 + 1), C (c k) * P k ∧
    (∀ k ≤ 4, 0 < c k) ∧ f.eval 1 / c 0 = 12 ∧
    (∀ x : Fin 12 → E 3, (∀ i, ‖x i‖ = 1) → ∃ i j, i ≠ j ∧ u ≤ ⟪x i, x j⟫) ∧
    (∀ i, ‖Dozen.vec Dozen.phi i‖ = 1) ∧ Dozen.products Dozen.phi = {u,-u,-1} :=
  ⟨fun k hk => isP_P k (by omega), expansion, coefficients,
    (div_eq_iff (coefficients 0 (by decide)).ne').mpr eq,
    bound, Dozen.unit _, Dozen.golden⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Golden
