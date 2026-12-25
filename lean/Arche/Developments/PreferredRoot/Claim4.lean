import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace Arche.Developments.PreferredRoot.Claim4

open Matrix

/-!
Certificate for the claim `m4` of `dev.lin.spectral.root.the-preferred-root`, the examples of the
section "Products and order". A real matrix is positive if it is symmetric and its form has no
negative value; this is Mathlib's `Matrix.PosSemidef`.
-/

/-- `A ≤ B` for real symmetric matrices of size two: the difference `B - A` is positive. -/
def Below (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop := (B - A).PosSemidef

/-- A symmetric matrix of size two is positive exactly if its form has no negative value. -/
theorem pos_iff (a b d : ℝ) : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔
    ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩ x y
    have := h ![x, y]
    simp [dotProduct, mulVec, Fin.sum_univ_two] at this
    linarith
  · intro h
    refine ⟨?_, fun v => ?_⟩
    · unfold IsHermitian
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have := h (v 0) (v 1)
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      linarith

/-- The claim `m4`. -/
theorem certificate :
    -- `0 ≤ A ≤ B`, but `B² - A²` has the determinant `-1` and is not positive
    (Below 0 !![1, 0; 0, 0] ∧ Below !![1, 0; 0, 0] !![2, 1; 1, 1] ∧
      (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - !![1, 0; 0, 0] ^ 2 = !![4, 3; 3, 2] ∧
      (!![4, 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ∧
      ¬ (!![4, 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ Below (!![1, 0; 0, 0] ^ 2) (!![2, 1; 1, 1] ^ 2)) ∧
    -- two matrices that cannot be compared
    (¬ Below !![1, 0; 0, 0] !![0, 0; 0, 1] ∧ ¬ Below !![0, 0; 0, 1] !![1, 0; 0, 0]) ∧
    -- positive entries do not make a matrix positive
    ¬ (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hsq : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - !![1, 0; 0, 0] ^ 2 =
      !![4, 3; 3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hneg : ¬ (!![4, 3; 3, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    intro h
    have := (pos_iff _ _ _).1 h 3 (-4)
    norm_num at this
  refine ⟨⟨?_, ?_, hsq, ?_, hneg, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold Below
    rw [sub_zero, pos_iff]
    intro x y
    nlinarith [sq_nonneg x]
  · have e : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 0; 0, 0] = !![1, 1; 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    unfold Below
    rw [e, pos_iff]
    intro x y
    nlinarith [sq_nonneg (x + y)]
  · norm_num [det_fin_two]
  · unfold Below
    rwa [hsq]
  · intro h
    have := h.diag_nonneg (i := 0)
    norm_num at this
  · intro h
    have := h.diag_nonneg (i := 1)
    norm_num at this
  · intro h
    have := (pos_iff _ _ _).1 h 1 (-1)
    norm_num at this

end Arche.Developments.PreferredRoot.Claim4
