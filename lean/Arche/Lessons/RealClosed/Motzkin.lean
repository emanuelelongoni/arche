import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The polynomial of Motzkin (x.logic.real.motzkin.solution) -/

namespace Arche.Lessons.RealClosed.Motzkin

/-! ### Steps 1 and 2: the identity -/

/-- `M = x⁴y² + x²y⁴ - 3x²y² + 1`, in an arbitrary commutative ring. -/
def M {A : Type*} [CommRing A] (x y : A) : A := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1

section Identity
variable {A : Type*} [CommRing A]

/-- Step 1, with `s = x² + y²` and `t = x²y²`. -/
lemma M_eq (x y : A) : M x y = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2) - 3 * (x ^ 2 * y ^ 2) + 1 := by
  rw [M]; ring

lemma sq_sub_sq (x y : A) :
    (x ^ 2 - y ^ 2) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 - 4 * (x ^ 2 * y ^ 2) := by ring

lemma identity_st (s t : A) :
    t * (s + 1) * (s - 2) ^ 2 + (s ^ 2 - 4 * t) = s ^ 2 * (t * s - 3 * t + 1) := by
  have h : (s + 1) * (s - 2) ^ 2 = s ^ 3 - 3 * s ^ 2 + 4 := by ring
  rw [mul_assoc, h]
  ring

/-- Step 2, the identity. -/
lemma identity (x y : A) : (x ^ 2 + y ^ 2) ^ 2 * M x y =
    x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 + 1) * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 := by
  rw [M_eq, sq_sub_sq, identity_st]

/-- Step 2, the right side is a sum of squares. -/
lemma right_side (x y : A) :
    x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 + 1) * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 =
    (x ^ 2 * y * (x ^ 2 + y ^ 2 - 2)) ^ 2 + (x * y ^ 2 * (x ^ 2 + y ^ 2 - 2)) ^ 2 +
      (x * y * (x ^ 2 + y ^ 2 - 2)) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 := by ring

end Identity

/-- `M ≥ 0`: by the identity if `(x, y) ≠ (0, 0)`, and `M(0, 0) = 1`. -/
lemma M_nonneg (x y : ℝ) : 0 ≤ M x y := by
  rcases (by positivity : 0 ≤ x ^ 2 + y ^ 2).eq_or_lt with h | h
  · obtain ⟨hx, hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)).1 h.symm
    simp [M, pow_eq_zero_iff two_ne_zero |>.1 hx]
  · refine nonneg_of_mul_nonneg_right ?_ (pow_pos h 2)
    rw [identity, right_side]
    positivity

/-- `M` is `0` exactly for `x² = y² = 1`. -/
lemma M_eq_zero_iff (x y : ℝ) : M x y = 0 ↔ x ^ 2 = 1 ∧ y ^ 2 = 1 := by
  constructor
  · intro h
    have h1 := identity x y
    rw [h, mul_zero] at h1
    obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).1 h1.symm
    have h4 : x ^ 2 = y ^ 2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    have h5 : x ^ 2 * y ^ 2 ≠ 0 := fun h0 => by
      have h6 := M_eq x y
      rw [h, h0] at h6
      norm_num at h6
    have h6 : x ^ 2 + y ^ 2 - 2 = 0 := by
      have : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
      simpa [h5, this] using h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [M_eq, h1, h2]; norm_num

/-! ### `M` is not a sum of squares of polynomials

This is claimed in the exercise, but not proved in the solution. Let `M = ∑ gᵢ²`. The highest powers of
`y` do not cancel, so `gᵢ = pᵢ + qᵢ y + hᵢ y²` with `pᵢ, qᵢ, hᵢ` in `ℝ[x]`, `∑ pᵢ² = 1` and `∑ hᵢ² = x²`.
So `pᵢ = aᵢ` is constant and `hᵢ = cᵢ x`. The coefficient of `y²` is `x⁴ - 3x² = ∑ qᵢ² + 2x ∑ aᵢcᵢ`. For
`x = 0` one sees `qᵢ(0) = 0`. So the coefficient of `x²` is `-3 = ∑ bᵢ²`, where `bᵢ` is the coefficient
of `x` in `qᵢ`. -/

section NotSum
open Polynomial

/-- In the ring `A` a sum of squares is `0` only if all members are `0`. -/
def NoCancel (A : Type*) [CommRing A] : Prop :=
  ∀ (n : ℕ) (f : Fin n → A), ∑ i, f i ^ 2 = 0 → ∀ i, f i = 0

lemma noCancel_real : NoCancel ℝ := fun n f h i => by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (f i)).1 h i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- The highest powers in a sum of squares do not cancel. -/
lemma natDegree_le {A : Type*} [CommRing A] (hA : NoCancel A) {n : ℕ} (g : Fin n → A[X]) (d : ℕ)
    (h : (∑ i, g i ^ 2).natDegree ≤ 2 * d) (i : Fin n) : (g i).natDegree ≤ d := by
  have key : ∀ k, ∀ e, d ≤ e → (∀ i, (g i).natDegree ≤ e + k) → ∀ i, (g i).natDegree ≤ e := by
    intro k
    induction k with
    | zero => exact fun e _ h => h
    | succ k ih =>
      intro e he hk
      refine ih e he fun i => natDegree_le_pred (n := e + k + 1) (hk i)
        (hA n (fun i => (g i).coeff (e + k + 1)) ?_ i)
      have h1 : (∑ i, g i ^ 2).coeff (2 * (e + k + 1)) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [finsetSum_coeff] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => (coeff_pow_of_natDegree_le (hk i)).symm
  exact key (∑ i, (g i).natDegree) d le_rfl
    (fun i => (Finset.single_le_sum (f := fun i => (g i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _)) i

lemma noCancel_poly : NoCancel ℝ[X] := fun n f h i => by
  refine Polynomial.funext fun r => ?_
  have := congrArg (eval r) h
  simp only [eval_finsetSum, eval_pow, eval_zero] at this
  simpa using noCancel_real n (fun i => eval r (f i)) this i

/-- The proof for `ℝ[x][y]`. -/
lemma not_sum {n : ℕ} (g : Fin n → ℝ[X][X]) (h : M (C X : ℝ[X][X]) X = ∑ i, g i ^ 2) : False := by
  have hM : (M (C X) X : ℝ[X][X]) = C (X ^ 2) * X ^ 4 + C (X ^ 4 - 3 * X ^ 2) * X ^ 2 + C 1 := by
    simp only [M, C_sub, C_mul, C_pow, C_1, map_ofNat]; ring
  have hc : ∀ k, (M (C X) X : ℝ[X][X]).coeff k =
      (if k = 4 then X ^ 2 else 0) + (if k = 2 then X ^ 4 - 3 * X ^ 2 else 0) +
        if k = 0 then 1 else 0 := fun k => by
    rw [hM, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C]
  have hdeg : ∀ i, (g i).natDegree ≤ 2 := natDegree_le noCancel_poly g 2 (by
    rw [← h, hM]; compute_degree)
  -- the coefficients of `1`, `y²` and `y⁴`
  have h0 : ∑ i, (g i).coeff 0 ^ 2 = 1 := by
    have := hc 0
    rw [h, finsetSum_coeff] at this
    simpa [sq, mul_coeff_zero] using this
  have h4 : ∑ i, (g i).coeff 2 ^ 2 = X ^ 2 := by
    have := hc 4
    rw [h, finsetSum_coeff] at this
    simpa [coeff_pow_of_natDegree_le (m := 2) (hdeg _)] using this
  have h2 : ∑ i, ((g i).coeff 1 ^ 2 + 2 * ((g i).coeff 0 * (g i).coeff 2)) =
      X ^ 4 - 3 * X ^ 2 := by
    have := hc 2
    rw [h, finsetSum_coeff] at this
    simp only [ite_true, zero_add, add_zero, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 0 by decide,
      ite_false] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq (g i), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  -- `pᵢ` is constant and `hᵢ = cᵢ x`
  have hp : ∀ i, ((g i).coeff 0).natDegree ≤ 0 := natDegree_le noCancel_real _ 0 (by simp [h0])
  have hh : ∀ i, ((g i).coeff 2).natDegree ≤ 1 := natDegree_le noCancel_real _ 1 (by simp [h4])
  have hh0 : ∀ i, ((g i).coeff 2).coeff 0 = 0 := noCancel_real n _ (by
    have := congrArg (eval 0) h4
    simpa [eval_finsetSum, coeff_zero_eq_eval_zero] using this)
  -- `qᵢ(0) = 0`
  have hq0 : ∀ i, ((g i).coeff 1).coeff 0 = 0 := noCancel_real n _ (by
    have := congrArg (eval 0) h2
    simpa [eval_finsetSum, ← coeff_zero_eq_eval_zero, hh0] using this)
  -- the coefficient of `x² y²`
  have h22 := congrArg (fun p : ℝ[X] => p.coeff 2) h2
  have e : ∀ i, ((g i).coeff 1 ^ 2 + 2 * ((g i).coeff 0 * (g i).coeff 2)).coeff 2 =
      ((g i).coeff 1).coeff 1 ^ 2 := fun i => by
    have e1 : ((g i).coeff 1 ^ 2).coeff 2 = ((g i).coeff 1).coeff 1 ^ 2 := by
      rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0]
      ring
    have e2 : ((g i).coeff 0 * (g i).coeff 2).coeff 2 = 0 := by
      refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
      have := hp i
      have := hh i
      omega
    rw [coeff_add, e1, ← C_ofNat, coeff_C_mul, e2, mul_zero, add_zero]
  have e3 : (X ^ 4 - 3 * X ^ 2 : ℝ[X]).coeff 2 = -3 := by
    rw [← C_ofNat, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow]; norm_num
  simp only [finsetSum_coeff, e, e3] at h22
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (((g i).coeff 1).coeff 1)]

end NotSum

open MvPolynomial in
/-- x.logic.real.motzkin.solution, for polynomials in `x = X 0` and `y = X 1` over `ℝ`. With
`p = (x² + y²)² ≠ 0`, a square, the product `pM` is the sum of the squares of four polynomials.
`M` has no negative values, is `0` exactly for `x² = y² = 1`, and is not a sum of squares. -/
theorem motzkin :
    let x : MvPolynomial (Fin 2) ℝ := X 0
    let y : MvPolynomial (Fin 2) ℝ := X 1
    let M := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1
    (x ^ 2 + y ^ 2) ^ 2 ≠ 0 ∧
    (x ^ 2 + y ^ 2) ^ 2 * M =
      x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 + 1) * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 ∧
    (x ^ 2 + y ^ 2) ^ 2 * M =
      (x ^ 2 * y * (x ^ 2 + y ^ 2 - 2)) ^ 2 + (x * y ^ 2 * (x ^ 2 + y ^ 2 - 2)) ^ 2 +
        (x * y * (x ^ 2 + y ^ 2 - 2)) ^ 2 + (x ^ 2 - y ^ 2) ^ 2 ∧
    (∀ v : Fin 2 → ℝ, 0 ≤ eval v M) ∧
    (∀ v : Fin 2 → ℝ, eval v M = 0 ↔ v 0 ^ 2 = 1 ∧ v 1 ^ 2 = 1) ∧
    ¬ ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin 2) ℝ), M = ∑ i, g i ^ 2 := by
  intro x y M'
  have hev : ∀ v : Fin 2 → ℝ, eval v M' = M (v 0) (v 1) := fun v => by simp [M', M, x, y]
  refine ⟨fun h => ?_, identity x y, (identity x y).trans (right_side x y),
    fun v => hev v ▸ M_nonneg _ _, fun v => hev v ▸ M_eq_zero_iff _ _, ?_⟩
  · have := congrArg (eval fun _ => (1 : ℝ)) h
    norm_num [x, y] at this
  · rintro ⟨n, g, h⟩
    let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ) :=
      aeval ![Polynomial.C Polynomial.X, Polynomial.X]
    refine not_sum (fun i => φ (g i)) ?_
    have := congrArg φ h
    rw [map_sum] at this
    simp only [map_pow] at this
    rw [← this]
    simp [M', M, x, y, φ]

end Arche.Lessons.RealClosed.Motzkin
