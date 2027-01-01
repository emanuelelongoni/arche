import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Drills.Items.MirrorThenTurn

/-!
Certificates for two drills of `library/drills/dev.lin.plane.product.mirror-then-turn.yaml`.

A table carries the point `x` of the real plane to `M *ᵥ x`.
-/

open Matrix

/-- Two tables that do the same to every point are equal. -/
theorem eq_of_points {M N : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N :=
  mulVec_injective (funext h)

/-- `which-comes-first`: let `S` be the table that carries every `(x, y)` to `(2x, y)` and `Q` the
one that carries every `(x, y)` to `(-y, x)`. The only table that stretches first and then turns, so
that `v` goes to `Q (S v)`, is `QS`, and `QS` has the rows `0, -1` and `2, 0`. The product `SQ`
turns first and then stretches; it has the rows `0, -2` and `1, 0`, and does something else. So the
equations of the third and the fourth option are false. The explanation: with `S` first, `(1, 0)`
goes to `(2, 0)` and then to `(0, 2)`, and `(0, 1)` stays and then goes to `(-1, 0)`. -/
theorem which_comes_first (S Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ x y : ℝ, S *ᵥ ![x, y] = ![2 * x, y]) (hQ : ∀ x y : ℝ, Q *ᵥ ![x, y] = ![-y, x]) :
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ v, M *ᵥ v = Q *ᵥ (S *ᵥ v)) ↔ M = Q * S) ∧
    Q * S = !![0, -1; 2, 0] ∧
    ((∀ v, (S * Q) *ᵥ v = S *ᵥ (Q *ᵥ v)) ∧ S * Q = !![0, -2; 1, 0] ∧
      ¬ ∀ v, (S * Q) *ᵥ v = Q *ᵥ (S *ᵥ v)) ∧
    (S * Q ≠ !![0, -1; 2, 0] ∧ Q * S ≠ !![0, -2; 1, 0] ∧
      ¬ ∀ v, !![0, -2; 1, 0] *ᵥ v = Q *ᵥ (S *ᵥ v)) ∧
    (S = !![2, 0; 0, 1] ∧ Q = !![0, -1; 1, 0]) ∧
    (S *ᵥ ![1, 0] = ![2, 0] ∧ Q *ᵥ ![2, 0] = ![0, 2] ∧ S *ᵥ ![0, 1] = ![0, 1] ∧
      Q *ᵥ ![0, 1] = ![-1, 0]) := by
  have eS : S = !![2, 0; 0, 1] := eq_of_points fun v => by
    rw [← List.ofFn_inj.1 (show List.ofFn ![v 0, v 1] = List.ofFn v by simp), hS]
    ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have eQ : Q = !![0, -1; 1, 0] := eq_of_points fun v => by
    rw [← List.ofFn_inj.1 (show List.ofFn ![v 0, v 1] = List.ofFn v by simp), hQ]
    ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ v, M *ᵥ v = Q *ᵥ (S *ᵥ v)) ↔ M = Q * S := by
    intro M
    constructor
    · exact fun h => eq_of_points fun v => by rw [h, mulVec_mulVec]
    · rintro rfl v
      rw [mulVec_mulVec]
  have e1 : Q * S = !![0, -1; 2, 0] := by rw [eQ, eS]; simp
  have e2 : S * Q = !![0, -2; 1, 0] := by rw [eQ, eS]; simp
  have n : (!![0, -1; 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![0, -2; 1, 0] := fun h => by
    have := congrFun (congrFun h 1) 0
    norm_num at this
  refine ⟨key, e1, ⟨fun v => (mulVec_mulVec _ _ _).symm, e2, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨eS, eQ⟩, ?_, ?_, ?_,
    ?_⟩
  · rw [key, e1, e2]; exact n.symm
  · rw [e2]; exact n.symm
  · rw [e1]; exact n
  · rw [key, e1]; exact n.symm
  · rw [hS]; norm_num
  · rw [hQ]; norm_num
  · rw [hS]; norm_num
  · rw [hQ]

/-- `power-of-a-slide`: the fiftieth power of the table `M` with the rows `1, 3` and `0, 1` has the
entry `150` in the first row and the second column and `1` in the first row and the first column.
Its rows are `1, 150` and `0, 1`, and the `n`-th power has the rows `1, 3n` and `0, 1`. The
explanation: `M` carries `(x, y)` to `(x + 3y, y)`, and its fiftieth power carries it to `(x + 150y,
y)`. -/
theorem power_of_a_slide (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M = !![1, 3; 0, 1]) :
    ((M ^ 50) 0 1 = 150 ∧ (M ^ 50) 0 0 = 1) ∧ M ^ 50 = !![1, 150; 0, 1] ∧
    (∀ n : ℕ, M ^ n = !![1, 3 * (n : ℝ); 0, 1]) ∧
    (∀ x y : ℝ, M *ᵥ ![x, y] = ![x + 3 * y, y]) ∧
    (∀ x y : ℝ, (M ^ 50) *ᵥ ![x, y] = ![x + 150 * y, y]) := by
  have p : ∀ n : ℕ, M ^ n = !![1, 3 * (n : ℝ); 0, 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, ih, hM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have h : M ^ 50 = !![1, 150; 0, 1] := by rw [p]; norm_num
  refine ⟨by rw [h]; simp, h, p, fun x y => ?_, fun x y => ?_⟩
  · rw [hM]; ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · rw [h]; ext i; fin_cases i <;> simp [mulVec, dotProduct]

end Arche.Drills.Items.MirrorThenTurn
