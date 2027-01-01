import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Circle
open Polynomial

theorem zero_circle (f g : ℝ[X][X]) :
    (∀ x y : ℝ, x^2 + y^2 = 1 → f.evalEval x y = g.evalEval x y) ↔
    C (X^2) + X^2 - 1 ∣ f - g := by
  let q : ℝ[X][X] := X^2 - C (1 - X^2)
  have he : C (X^2) + X^2 - 1 = q := by unfold q; rw [map_sub, map_one]; ring
  rw [he]
  have van (x y : ℝ) (h : x^2 + y^2 = 1) : q.evalEval x y = 0 := by
    simp [q, evalEval]
    linarith
  constructor
  · intro h
    let r := (f-g) %ₘ q
    have div : r + q * ((f-g) /ₘ q) = f-g := modByMonic_add_div _ _
    have hd : r.natDegree < 2 := by
      by_cases hr : r = 0
      · simp [hr]
      rw [natDegree_lt_iff_degree_lt hr, ← degree_X_pow_sub_C (by decide : 0 < 2) (1-X^2 : ℝ[X])]
      exact degree_modByMonic_lt _ (monic_X_pow_sub_C _ (by decide))
    have hr : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      simpa [Finset.sum_range_succ] using r.as_sum_range_C_mul_X_pow' hd
    have both (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
        (r.coeff 0).eval x = 0 ∧ (r.coeff 1).eval x = 0 := by
      have v (y : ℝ) (hy : x^2 + y^2 = 1) :
          (r.coeff 0).eval x + (r.coeff 1).eval x * y = 0 := by
        have d := congrArg (evalEval x y) div
        rw [evalEval_add, evalEval_mul, van x y hy, zero_mul, add_zero, evalEval_sub,
          h x y hy, sub_self, hr] at d
        simpa [evalEval] using d
      have hp : 0 < 1-x^2 := by nlinarith [hx.1, hx.2]
      have a := v (Real.sqrt (1-x^2)) (by rw [Real.sq_sqrt hp.le]; ring)
      have b := v (-Real.sqrt (1-x^2)) (by rw [neg_sq, Real.sq_sqrt hp.le]; ring)
      exact ⟨by linarith, (mul_eq_zero.mp (show (r.coeff 1).eval x * Real.sqrt (1-x^2) = 0 by
        linarith)).resolve_right (Real.sqrt_pos.mpr hp).ne'⟩
    have hi := Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)
    have h₀ := eq_zero_of_infinite_isRoot (r.coeff 0) (hi.mono fun x hx => (both x hx).1)
    have h₁ := eq_zero_of_infinite_isRoot (r.coeff 1) (hi.mono fun x hx => (both x hx).2)
    rw [hr, h₀, h₁, map_zero, zero_mul, zero_add, zero_add] at div
    exact ⟨_,div.symm⟩
  · rintro ⟨k,hk⟩ x y h
    rw [← sub_eq_zero, ← evalEval_sub, hk, evalEval_mul, van x y h, zero_mul]

end Arche.Lessons.Astra.TreatisesHalvesZero.Circle
