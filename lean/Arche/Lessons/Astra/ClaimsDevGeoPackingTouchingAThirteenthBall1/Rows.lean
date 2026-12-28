import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen
import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Rows

open Polynomial Arche.Lessons.Packing.Slices Arche.Lessons.Packing.PositivePolynomials
open Arche.Lessons.Pde.MeanValue (E)
open Dozen (Index vec phi)
open scoped RealInnerProductSpace
noncomputable section

/-- Legendre polynomials, normalized to equal 1 at 1. -/
def L (k : ℕ) : ℝ[X] := (existsUnique_isP (n := 3) le_rfl k).exists.choose

lemma spec (k : ℕ) : IsP 3 k (L k) :=
  (existsUnique_isP (n := 3) le_rfl k).exists.choose_spec

def F (t : ℝ) : ℝ := 105 + 186 * (L 1).eval t + 368 * (L 2).eval t +
  182 * (L 3).eval t + 209 * (L 4).eval t + 45 * (L 9).eval t

/-- Reflection preserves orthogonality and negates the leading coefficient in odd degree. -/
private lemma odd_eval (k : ℕ) (odd : Odd k) (t : ℝ) :
    (L k).eval (-t) = -(L k).eval t := by
  let p := L k
  have hp : IsP 3 k p := spec k
  have m : p.comp (-X) = C ((p.comp (-X)).eval 1) * p := by
    refine hp.multiple le_rfl (by rw [degree_comp_neg_X, hp.degree]; exact_mod_cast k.lt_succ_self) ?_
    intro q hq
    have e := hp.L_mul le_rfl (p := q.comp (-X)) (by rwa [degree_comp_neg_X])
    rw [L_eq] at e ⊢
    have inv := intervalIntegral.integral_comp_neg
      (a := (-1 : ℝ)) (b := 1) (fun x => (p * q.comp (-X)).eval x * weight 3 x)
    rw [neg_neg, e] at inv
    simpa only [neg_neg, eval_mul, eval_comp, eval_neg, eval_X, weight, neg_sq] using inv
  have nz : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => by
    have := hp.one
    simp [h] at this
  have lead := congrArg leadingCoeff m
  rw [comp_neg_X_leadingCoeff_eq, leadingCoeff_mul, leadingCoeff_C,
    natDegree_eq_of_degree_eq_some hp.degree, odd.neg_one_pow] at lead
  have c := mul_right_cancel₀ nz lead
  rw [← c] at m
  have e := congrArg (eval t) m
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, neg_one_mul] using e

def ico := vec phi

/-- Each row contains an antipodal pair and five of each of the other two values. -/
theorem row (f : ℝ → ℝ) (i : Index) :
    ∑ j, f ⟪ico i, ico j⟫ =
      f 1 + f (-1) + 5*f (1/Real.sqrt 5) + 5*f (-(1/Real.sqrt 5)) := by
  rw [← Finset.sum_fiberwise Finset.univ (Dozen.code i)]
  have fibre (k : Fin 6) :
      ∑ j ∈ Finset.univ.filter (fun j => Dozen.code i j = k), f ⟪ico i, ico j⟫ =
        (if k < 4 then (1:ℝ) else 4) * f (Dozen.value phi k) := by
    have h := Finset.sum_congr (s₁ := Finset.univ.filter (fun j => Dozen.code i j = k))
      rfl (fun j hj => show f ⟪ico i, ico j⟫ = f (Dozen.value phi k) by
        rw [ico, Dozen.dot, (Finset.mem_filter.mp hj).2])
    rw [h, Finset.sum_const, nsmul_eq_mul, Dozen.counts]
    split <;> norm_num
  simp only [fibre]
  norm_num [Fin.sum_univ_succ, Dozen.value, Dozen.goldenAB.1, Dozen.goldenAB.2]
  ring

def degrees : Finset ℕ := {1,2,3,4,9}

lemma vanishes (i : Index) (k : ℕ) (hk : k ∈ degrees) :
    ∑ j, (L k).eval ⟪ico i, ico j⟫ = 0 := by
  rw [row (fun t => (L k).eval t)]
  by_cases odd : Odd k
  · rw [odd_eval k odd, odd_eval k odd]
    ring
  have h : k = 2 ∨ k = 4 := by
    simp [degrees] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | exact (odd (by decide)).elim | simp
  have eq := (existsUnique_isP (n := 3) le_rfl k).unique (spec k) (Shared.isP_P k (by omega))
  have fourth : (Real.sqrt 5)^4 = 25 := by
    calc
      _ = ((Real.sqrt 5)^2)^2 := by ring
      _ = 25 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [eq]
  rcases h with rfl|rfl <;> norm_num [Shared.P, fourth]

lemma score_sum {ι : Type} [Fintype ι] (g : ι → ℝ) :
    ∑ i, F (g i) = 105 * Fintype.card ι +
      186 * ∑ i, (L 1).eval (g i) + 368 * ∑ i, (L 2).eval (g i) +
      182 * ∑ i, (L 3).eval (g i) + 209 * ∑ i, (L 4).eval (g i) +
      45 * ∑ i, (L 9).eval (g i) := by
  simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

lemma average {N : ℕ} (x : Fin N → E 3) (hx : ∀ i, ‖x i‖ = 1) :
    105 * N ≤ (∑ i, ∑ j, F ⟪x i, x j⟫) / N := by
  by_cases h : N = 0
  · simp [h]
  apply (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr
  have H (k : ℕ) := positive le_rfl (spec k) x hx
  have rows (i : Fin N) := score_sum (fun j => ⟪x i, x j⟫)
  simp only [rows, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  linarith [H 1,H 2,H 3,H 4,H 9]

/-- m6. Row sums at the icosahedron, and the bound on the mean for every configuration. -/
theorem certificate :
    (∀ k, IsP 3 k (L k)) ∧
    (∀ i, ∑ j, F ⟪ico i, ico j⟫ = 1260) ∧
    (∀ k ∈ degrees, ∑ i, ∑ j, (L k).eval ⟪ico i, ico j⟫ = 0) ∧
    ∀ (N : ℕ) (x : Fin N → E 3), (∀ i, ‖x i‖ = 1) →
      105 * N ≤ (∑ i, ∑ j, F ⟪x i, x j⟫) / N := by
  refine ⟨spec, ?_, fun k hk => Finset.sum_eq_zero fun i _ => vanishes i k hk, fun _ => average⟩
  intro i
  rw [score_sum (fun j => ⟪ico i, ico j⟫)]
  rw [vanishes i 1 (by decide),vanishes i 2 (by decide),vanishes i 3 (by decide),
    vanishes i 4 (by decide),vanishes i 9 (by decide)]
  norm_num [Index]

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Rows
