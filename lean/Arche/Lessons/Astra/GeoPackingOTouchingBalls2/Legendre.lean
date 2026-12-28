import Arche.Lessons.Packing.PositivePolynomials

/-!
The Legendre expansion for the three-dimensional kissing-number bound.
We specialize the moment argument of Packing.Delsarte to the six degrees in F.
-/

open Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Legendre
noncomputable section

def F (t : ℝ) : ℝ :=
  (546975*t^9-1158300*t^7+810810*t^5+117040*t^4-149660*t^3-29664*t^2+3039*t-80)/128

def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => C (3 / 2) * X ^ 2 + C (-1 / 2)
  | 3 => C (5 / 2) * X ^ 3 + C (-3 / 2) * X
  | 4 => C (35 / 8) * X ^ 4 + C (-30 / 8) * X ^ 2 + C (3 / 8)
  | 9 => C (12155 / 128) * X ^ 9 + C (-25740 / 128) * X ^ 7 + C (18018 / 128) * X ^ 5 +
      C (-4620 / 128) * X ^ 3 + C (315 / 128) * X
  | _ => 0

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

set_option maxHeartbeats 1600000 in
lemma isP_P (k : ℕ) (hk : k ≤ 4 ∨ k = 9) : IsP 3 k (P k) := by
  have m2 := step3 0
  have m4 := step3 2
  have m6 := step3 4
  have m8 := step3 6
  have m10 := step3 8
  have m12 := step3 10
  have m14 := step3 12
  have m16 := step3 14
  have m1 := odd3 0
  have m3 := odd3 1
  have m5 := odd3 2
  have m7 := odd3 3
  have m9 := odd3 4
  have m11 := odd3 5
  have m13 := odd3 6
  have m15 := odd3 7
  have m17 := odd3 8
  norm_num at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17
  have mono (a : ℝ) (i j : ℕ) : L3 (C a * X ^ i * X ^ j) = a * L3 (X ^ (i + j)) := by
    rw [mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have mono1 (a : ℝ) (j : ℕ) : L3 (C a * X * X ^ j) = a * L3 (X ^ (1 + j)) := by
    simpa using mono a 1 j
  have mono0 (a : ℝ) (j : ℕ) : L3 (C a * X ^ j) = a * L3 (X ^ j) := by
    simpa using mono a 0 j
  rcases hk with hk | rfl
  all_goals try interval_cases k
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
    norm_num [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17]
  all_goals first | done | ring


lemma expansion (t : ℝ) :
    F t = 105 + 186 * (P 1).eval t + 368 * (P 2).eval t + 182 * (P 3).eval t +
      209 * (P 4).eval t + 45 * (P 9).eval t := by
  simp only [F, P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

theorem lower {N : ℕ} (x : Fin N → E 3) (hx : ∀ i, ‖x i‖ = 1) :
    105 * (N : ℝ) ^ 2 ≤ ∑ i, ∑ j, F ⟪x i, x j⟫ := by
  have pos (k : ℕ) (hk : k ≤ 4 ∨ k = 9) :=
    Packing.PositivePolynomials.positive (by decide) (isP_P k hk) x hx
  simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [pos 1 (by decide), pos 2 (by decide), pos 3 (by decide),
    pos 4 (by decide), pos 9 (by decide)]

end

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Legendre
