import Arche.Lessons.First.W7Extensions.FourNumbers
import Arche.Lessons.First.W7Extensions.Multiplication

/-! The matrix of multiplication by `s = √2 + √3` in the basis `1, √2, √3, √6` of
`L = ℚ(√2, √3)`, its characteristic polynomial, and the minimal polynomial of `s`. -/

noncomputable section
namespace Arche.Lessons.First.W7Extensions.SumMatrix

open Polynomial Module Matrix IntermediateField FourNumbers Multiplication

/-- The matrix `M_s`. -/
def Ms : Matrix (Fin 4) (Fin 4) ℚ := !![0, 2, 3, 0; 1, 0, 0, 3; 1, 0, 0, 2; 0, 1, 1, 0]

/-- The number `s = √2 + √3` as an element of `L`. -/
def s : L := ⟨√2 + √3, add_mem (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))⟩

theorem s_val : (s : ℝ) = √2 + √3 := rfl

/-- The four products. -/
theorem products : (√2 + √3) * 1 = √2 + √(3 : ℝ) ∧ (√2 + √3) * √2 = 2 + √(6 : ℝ) ∧
    (√2 + √3) * √3 = 3 + √(6 : ℝ) ∧ (√2 + √3) * √6 = 3 * √2 + 2 * √(3 : ℝ) := by
  rw [root6]
  refine ⟨mul_one _, ?_, ?_, ?_⟩
  · linear_combination sq2
  · linear_combination sq3
  · linear_combination √3 * sq2 + √2 * sq3

/-- The coordinates of the products are the columns of `M_s`. -/
theorem matrix (b : Basis (Fin 4) ℚ L) (h0 : (b 0 : ℝ) = 1) (h1 : (b 1 : ℝ) = √2)
    (h2 : (b 2 : ℝ) = √3) (h3 : (b 3 : ℝ) = √6) : mat b s = Ms := by
  obtain ⟨p0, p1, p2, p3⟩ := products
  have column (j : Fin 4) : s * b j = ∑ i, Ms i j • b i := by
    apply Subtype.ext
    fin_cases j <;>
      simp [Fin.sum_univ_four, Ms, h0, h1, h2, h3, s_val, Algebra.smul_def, p1, p2, p3] <;>
      rfl
  apply Matrix.ext
  intro i j
  rw [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, column, b.repr_sum_self]

/-- The characteristic polynomial, from the determinant. -/
theorem charpoly : Ms.charpoly = X ^ 4 - 10 * X ^ 2 + 1 := by
  have e : Ms.charmatrix = !![X, -2, -3, 0; -1, X, 0, -3; -1, 0, X, -2; 0, -1, -1, X] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Ms, C_ofNat]
  rw [Matrix.charpoly, e]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- `s` is a root, because the matrix is. -/
theorem root : (√2 + √3 : ℝ) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 := by
  obtain ⟨b, h0, h1, h2, h3⟩ := basis
  have h := (step2 b s Ms.charpoly).2.mp (by
    rw [matrix b h0 h1 h2 h3]
    exact aeval_self_charpoly Ms)
  rw [charpoly] at h
  have ten : aeval s (10 : ℚ[X]) = 10 := map_ofNat _ 10
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, ten] at h
  exact congrArg (Subtype.val : L → ℝ) h

/-- The direct check. -/
theorem direct : (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) ∧ ((√2 + √3 : ℝ) ^ 2 - 5) ^ 2 = 24 := by
  have h : (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) := by
    rw [root6]
    linear_combination sq2 + sq3
  refine ⟨h, ?_⟩
  rw [h]
  linear_combination 4 * Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)

/-- The cube of `s`, and `√2` from it. -/
theorem cube : (√2 + √3) ^ 3 = 11 * √2 + 9 * √(3 : ℝ) ∧
    √(2 : ℝ) = 1 / 2 * ((√2 + √3) ^ 3 - 9 * (√2 + √3)) := by
  have h : (√2 + √3) ^ 3 = 11 * √2 + 9 * √(3 : ℝ) := by
    linear_combination (√2 + 3 * √3) * sq2 + (3 * √2 + √3) * sq3
  exact ⟨h, by rw [h]; ring⟩

/-- `ℚ(s) = L`. -/
theorem same_field : ℚ⟮√2 + √(3 : ℝ)⟯ = L := by
  have hs := mem_adjoin_simple_self ℚ (√2 + √(3 : ℝ))
  have h2 : √(2 : ℝ) ∈ ℚ⟮√2 + √(3 : ℝ)⟯ := by
    have h : (algebraMap ℚ ℝ (1 / 2)) * ((√2 + √3) ^ 3 - algebraMap ℚ ℝ 9 * (√2 + √3)) ∈
        ℚ⟮√2 + √(3 : ℝ)⟯ :=
      mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem hs 3) (mul_mem (IntermediateField.algebraMap_mem _ _) hs))
    convert h using 1
    simpa using cube.2
  have h3 : √(3 : ℝ) ∈ ℚ⟮√2 + √(3 : ℝ)⟯ := by
    simpa using sub_mem hs h2
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr s.2
  · refine adjoin_le_iff.mpr ?_
    rintro x (rfl | rfl)
    exacts [h2, h3]

/-- In `L` itself: `s` generates `L`, so the exponent `[L : ℚ(s)]` is `1`. -/
theorem exponent : finrank ℚ⟮s⟯ L = 1 := by
  rw [IntermediateField.finrank_eq_one_iff_eq_top]
  apply lift_injective L
  rw [lift_adjoin_simple, lift_top]
  exact same_field

/-- The characteristic polynomial is the minimal polynomial to the power `[L : ℚ(s)]`. -/
theorem power (b : Basis (Fin 4) ℚ L) :
    (mat b s).charpoly = minpoly ℚ (√2 + √(3 : ℝ)) ^ finrank ℚ⟮s⟯ L := by
  have : FiniteDimensional ℚ L := b.finiteDimensional_of_finite
  have hi : IsIntegral ℚ s := IsIntegral.of_finite ℚ s
  have h := ((multiplication b).2.2 s).2
  rw [← finrank_mul_finrank ℚ ℚ⟮s⟯ L, adjoin.finrank hi,
    Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hi)] at h
  rw [h, minpoly_eq s, s_val]

/-- `X⁴ - 10X² + 1` is the minimal polynomial. -/
theorem minimal : minpoly ℚ (√2 + √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 := by
  obtain ⟨b, h0, h1, h2, h3⟩ := basis
  have h := power b
  rw [exponent, pow_one, matrix b h0 h1 h2 h3, charpoly] at h
  exact h.symm

/-- `fld.extensions.eg-matrix`. -/
theorem sum_matrix :
    -- the matrix
    ((√2 + √3) * 1 = √2 + √(3 : ℝ) ∧ (√2 + √3) * √2 = 2 + √(6 : ℝ) ∧
      (√2 + √3) * √3 = 3 + √(6 : ℝ) ∧ (√2 + √3) * √6 = 3 * √2 + 2 * √(3 : ℝ)) ∧
    (∃ b : Basis (Fin 4) ℚ L,
      ((b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2 ∧ (b 2 : ℝ) = √3 ∧ (b 3 : ℝ) = √6) ∧
      LinearMap.toMatrix b b (LinearMap.mulLeft ℚ s) =
        !![0, 2, 3, 0; 1, 0, 0, 3; 1, 0, 0, 2; 0, 1, 1, 0] ∧
      -- the exponent
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℚ s)).charpoly =
        minpoly ℚ (√2 + √(3 : ℝ)) ^ finrank ℚ⟮s⟯ L) ∧
    -- the equation
    (!![0, 2, 3, 0; 1, 0, 0, 3; 1, 0, 0, 2; 0, 1, 1, 0] : Matrix (Fin 4) (Fin 4) ℚ).charpoly =
      X ^ 4 - 10 * X ^ 2 + 1 ∧
    (√2 + √3 : ℝ) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 ∧
    (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) ∧ ((√2 + √3 : ℝ) ^ 2 - 5) ^ 2 = 24 ∧
    -- the minimal polynomial
    (√2 + √3) ^ 3 = 11 * √2 + 9 * √(3 : ℝ) ∧
    √(2 : ℝ) = 1 / 2 * ((√2 + √3) ^ 3 - 9 * (√2 + √3)) ∧
    ℚ⟮√2 + √(3 : ℝ)⟯ = L ∧ finrank ℚ⟮s⟯ L = 1 ∧
    minpoly ℚ (√2 + √(3 : ℝ)) = X ^ 4 - 10 * X ^ 2 + 1 := by
  obtain ⟨b, h0, h1, h2, h3⟩ := basis
  exact ⟨products, ⟨b, ⟨h0, h1, h2, h3⟩, matrix b h0 h1 h2 h3, power b⟩, charpoly, root,
    direct.1, direct.2, cube.1, cube.2, same_field, exponent, minimal⟩

end Arche.Lessons.First.W7Extensions.SumMatrix
