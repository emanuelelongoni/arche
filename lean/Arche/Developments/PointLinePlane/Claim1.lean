import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim1

open Polynomial

/-!
Certificate for the claim `m1` of `dev.lin.invariant.flag.point-line-plane`, stated in the opening
and in the sections "Look for a matrix" and "Powers without roots".
-/

/-- The integer matrix of the page. -/
def A : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 1; 0, 1, 0]

theorem charpoly_A : A.charpoly = X ^ 3 - X - 1 := by
  simp only [Matrix.charpoly, Matrix.charmatrix, A, Matrix.det_fin_three]
  simp
  ring

theorem A_cube : A ^ 3 = A + 1 := by decide

/-- The traces of the powers follow the rule of the page. -/
theorem trace_step (k : ℕ) :
    (A ^ (k + 3)).trace = (A ^ (k + 1)).trace + (A ^ k).trace := by
  rw [pow_add, A_cube, mul_add, mul_one, ← pow_succ, Matrix.trace_add]

/-- Three numbers with the elementary symmetric functions `0, -1, 1` have the traces of the powers
of `A` as their sums of powers. -/
theorem sum_pow {x y z : ℂ} (hx : x ^ 3 - x - 1 = 0) (hy : y ^ 3 - y - 1 = 0)
    (hz : z ^ 3 - z - 1 = 0) (h1 : x + y + z = 0) (h2 : x * y + y * z + z * x = -1) (k : ℕ) :
    x ^ k + y ^ k + z ^ k = ((A ^ k).trace : ℤ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [Matrix.trace_one]; norm_num
    | 1, _ => simp [h1, A, Matrix.trace_fin_three]
    | 2, _ =>
      have : (A ^ 2).trace = 2 := by decide
      rw [this]
      push_cast
      linear_combination (x + y + z) * h1 - 2 * h2
    | k + 3, ih =>
      rw [trace_step]
      push_cast
      rw [← ih (k + 1) (by omega), ← ih k (by omega)]
      linear_combination x ^ k * hx + y ^ k * hy + z ^ k * hz

/-- A real solution lies between 1.3247 and 1.3248. -/
theorem exists_real_root : ∃ r : ℝ, 1.3247 < r ∧ r < 1.3248 ∧ r ^ 3 - r - 1 = 0 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 3 - r - 1) (Set.Icc 1.3247 1.3248) := by fun_prop
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ from by constructor <;> norm_num)
  exact ⟨r, hr.1, hr.2, h⟩

/-- No rational number solves the equation. -/
theorem no_rational_root (q : ℚ) : q ^ 3 - q - 1 ≠ 0 := by
  intro h
  have hm : (X ^ 3 - X - 1 : ℤ[X]).Monic := charpoly_A ▸ A.charpoly_monic
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic hm (r := q) (by simpa using h)
  have h1 : n ^ 3 - n - 1 = 0 := by
    have : ((n : ℚ)) = q := by simpa using hn
    rw [← this] at h
    exact_mod_cast h
  have h2 : n ∣ 1 := ⟨n ^ 2 - 1, by linear_combination -h1⟩
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h2) with rfl | rfl <;> norm_num at h1

/-- The claim `m1`. -/
theorem certificate :
    -- the characteristic polynomial of the integer matrix
    A.charpoly = X ^ 3 - X - 1 ∧
    -- three different complex solutions and no others; the first is real (about 1.3247), the others
    -- are not
    (∃ x y z : ℂ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (∀ t : ℂ, t ^ 3 - t - 1 = 0 ↔ t = x ∨ t = y ∨ t = z) ∧
      x.im = 0 ∧ y.im ≠ 0 ∧ z.im ≠ 0 ∧ (1.3247 < x.re ∧ x.re < 1.3248) ∧
      -- the sums of powers are the traces of the powers of the matrix, so integers
      (∀ k : ℕ, x ^ k + y ^ k + z ^ k = ((A ^ k).trace : ℤ)) ∧
      -- the first values, the rule, and the tenth
      (x ^ 0 + y ^ 0 + z ^ 0 = 3 ∧ x ^ 1 + y ^ 1 + z ^ 1 = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 2) ∧
      (∀ k : ℕ, x ^ (k + 3) + y ^ (k + 3) + z ^ (k + 3) =
        (x ^ (k + 1) + y ^ (k + 1) + z ^ (k + 1)) + (x ^ k + y ^ k + z ^ k)) ∧
      x ^ 10 + y ^ 10 + z ^ 10 = 17) ∧
    -- no solution is rational
    (∀ q : ℚ, q ^ 3 - q - 1 ≠ 0) := by
  refine ⟨charpoly_A, ?_, no_rational_root⟩
  obtain ⟨r, hr1, hr2, hr⟩ := exists_real_root
  have hd : 0 < 3 * r ^ 2 - 4 := by nlinarith
  set s : ℝ := √(3 * r ^ 2 - 4)
  have hs : s ^ 2 = 3 * r ^ 2 - 4 := Real.sq_sqrt hd.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hsC : (s : ℂ) ^ 2 = 3 * (r : ℂ) ^ 2 - 4 := by exact_mod_cast hs
  have hrC : (r : ℂ) ^ 3 - r - 1 = 0 := by exact_mod_cast hr
  have hI := Complex.I_sq
  let y : ℂ := ⟨-r / 2, s / 2⟩
  let z : ℂ := ⟨-r / 2, -(s / 2)⟩
  have hy : y = -r / 2 + s / 2 * Complex.I := by
    apply Complex.ext <;> simp [y]
  have hz : z = -r / 2 - s / 2 * Complex.I := by
    apply Complex.ext <;> simp [z]
  have hyi : y.im ≠ 0 := by simp only [y]; positivity
  have hzi : z.im ≠ 0 := by simp only [z]; exact neg_ne_zero.2 (by positivity)
  have hfac : ∀ t : ℂ, t ^ 3 - t - 1 = (t - r) * ((t - y) * (t - z)) := by
    intro t
    rw [hy, hz]
    linear_combination (t - r) * (s : ℂ) ^ 2 / 4 * hI - (t - r) / 4 * hsC + hrC
  have hroots : ∀ t : ℂ, t ^ 3 - t - 1 = 0 ↔ t = r ∨ t = y ∨ t = z := by
    intro t
    rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  have h1 : (r : ℂ) + y + z = 0 := by rw [hy, hz]; ring
  have h2 : (r : ℂ) * y + y * z + z * r = -1 := by
    rw [hy, hz]
    linear_combination -(s : ℂ) ^ 2 / 4 * hI + hsC / 4
  have hsum : ∀ k : ℕ, (r : ℂ) ^ k + y ^ k + z ^ k = ((A ^ k).trace : ℤ) :=
    sum_pow hrC ((hroots y).2 (by simp)) ((hroots z).2 (by simp)) h1 h2
  refine ⟨r, y, z, ?_, ?_, ?_, hroots, Complex.ofReal_im r, hyi, hzi,
    ⟨by simpa using hr1, by simpa using hr2⟩, hsum, ⟨?_, ?_, ?_⟩, fun k => ?_, ?_⟩
  · intro h
    exact hyi (by rw [← h]; exact Complex.ofReal_im r)
  · intro h
    exact hzi (by rw [← h]; exact Complex.ofReal_im r)
  · intro h
    have := congrArg Complex.im h
    simp only [y, z] at this
    linarith
  · norm_num
  · simpa using h1
  · rw [hsum, show (A ^ 2).trace = 2 by decide]; rfl
  · simp only [hsum, trace_step]; push_cast; rfl
  · rw [hsum, show (A ^ 10).trace = 17 by decide]; rfl

end Arche.Developments.PointLinePlane.Claim1
