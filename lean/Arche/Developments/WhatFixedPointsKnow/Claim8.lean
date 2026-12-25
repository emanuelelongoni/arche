import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "If the first step is not good". The plane is `EuclideanSpace ℝ (Fin 2)`, with the usual
distance, and `!₂[x, y]` is the point with the coordinates `x` and `y`.
-/

/-- The map `(x, y) ↦ (10y, x/20)`. -/
noncomputable def T (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[10 * p 1, 1 / 20 * p 0]

/-- The claim `m8`. -/
theorem certificate :
    (∀ x y : ℝ, T !₂[x, y] = !₂[10 * y, 1 / 20 * x]) ∧
    T !₂[0, 1] = !₂[10, 0] ∧
    (¬ ∃ q < 1, ∀ p p', dist (T p) (T p') ≤ q * dist p p') ∧
    (∀ x y : ℝ, T (T !₂[x, y]) = !₂[1 / 2 * x, 1 / 2 * y]) ∧
    (∀ p p', dist (T (T p)) (T (T p')) = 1 / 2 * dist p p') ∧
    ∀ p, T p = p ↔ p = 0 := by
  have twice (p : EuclideanSpace ℝ (Fin 2)) : T (T p) = (1 / 2 : ℝ) • p := by
    ext i
    fin_cases i <;> simp [T] <;> ring
  have first : T !₂[0, 1] = !₂[10, 0] := by simp [T]
  have zero : T 0 = 0 := by
    ext i
    fin_cases i <;> simp [T]
  refine ⟨fun x y => by simp [T], first, ?_, fun x y => ?_, fun p p' => ?_, fun p => ?_⟩
  · rintro ⟨q, hq, h⟩
    have := h !₂[0, 1] 0
    rw [first, zero, dist_zero_right, dist_zero_right] at this
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two] at this
    have ten : (1 : ℝ) ≤ √100 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  · rw [twice]
    ext i
    fin_cases i <;> simp
  · rw [twice, twice, dist_smul₀]
    norm_num
  · refine ⟨fun h => ?_, fun h => h ▸ zero⟩
    have e := twice p
    rw [h, h] at e
    ext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) e
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    simp only [PiLp.zero_apply]
    linarith

end Arche.Developments.WhatFixedPointsKnow.Claim8
