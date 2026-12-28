import Arche.Lessons.Packing.PositivePolynomials
open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Shared
noncomputable section

def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => C (3/2)*X^2+C (-1/2)
  | 3 => C (5/2)*X^3+C (-3/2)*X
  | 4 => C (35/8)*X^4+C (-30/8)*X^2+C (3/8)
  | 5 => C (63/8)*X^5+C (-70/8)*X^3+C (15/8)*X
  | _ => 0

-- Adapt the moment calculation from Packing.Delsarte to dimension three.
abbrev L3 := (W (n := 3) (by norm_num)).L

lemma step3 (j : ℕ) : L3 (X ^ (j + 2)) = (j + 1) / (j + 3) * L3 (X ^ j) := by
  have h := moment_step (n := 3) (by norm_num) j
  have : (j : ℝ) + 3 ≠ 0 := by positivity
  push_cast at h
  field_simp
  linarith

lemma odd3 (j : ℕ) : L3 (X ^ (2 * j + 1)) = 0 := by
  induction j with
  | zero => simpa using moment_one (n := 3) (by norm_num)
  | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, step3, ih, mul_zero]

/-- It is enough to test the powers of `t`. -/
lemma isP3 {k : ℕ} {P : ℝ[X]} (d : P.degree = k) (one : P.eval 1 = 1)
    (h : ∀ j < k, L3 (P * X ^ j) = 0) : IsP 3 k P := by
  refine ⟨d, one, fun p hp => ?_⟩
  have : L3 (P * p) = 0 := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j < k := by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hp
    rw [mul_left_comm, ← smul_eq_C_mul, map_smul, h j this, smul_zero]
  rw [L_eq] at this
  simpa only [eval_mul, weight] using this

lemma isP_P (k : ℕ) (hk : k ≤ 5) : IsP 3 k (P k) := by
  have m2 := step3 0
  have m4 := step3 2
  have m6 := step3 4
  have m8 := step3 6
  have m10 := step3 8
  have m1 := odd3 0
  have m3 := odd3 1
  have m5 := odd3 2
  have m7 := odd3 3
  have m9 := odd3 4
  have m11 := odd3 5
  norm_num at m2 m4 m6 m8 m10 m1 m3 m5 m7 m9 m11
  have mono (a : ℝ) (i j : ℕ) : L3 (C a * X ^ i * X ^ j) = a * L3 (X ^ (i + j)) := by
    rw [mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have mono1 (a : ℝ) (j : ℕ) : L3 (C a * X * X ^ j) = a * L3 (X ^ (1 + j)) := by
    simpa using mono a 1 j
  have mono0 (a : ℝ) (j : ℕ) : L3 (C a * X ^ j) = a * L3 (X ^ j) := by
    simpa using mono a 0 j
  interval_cases k
  all_goals
    refine isP3 ?_ (by norm_num [P]) fun j hj => ?_
    · first
        | exact degree_one
        | exact degree_X
        | exact le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun j hj => by
              have hj := WithBot.coe_lt_coe.mp hj
              simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
              repeat rw [ite_eq_right (by simp only [Nat.cast_ofNat, Nat.cast_id] at hj; omega)]
              norm_num)
            (le_degree_of_ne_zero (by norm_num [P, coeff_X, coeff_C, coeff_X_pow]))
  all_goals interval_cases j
  all_goals
    simp only [P, add_mul, map_add, mono, mono1, mono0]
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
  all_goals first | done | ring
