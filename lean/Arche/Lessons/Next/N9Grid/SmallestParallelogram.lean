import Arche.Lessons.Next.N9Grid.MinusFive
import Arche.Lessons.Next.N9Grid.SimilarMinors

/-!
# The two classes of integer matrices with the square `-5`

`mod.grid.minus-five.proof`. Steps 2, 3 and 4 are in `MinusFive`. Here is Step 1, by
`mod.grid.similar-minors`, and the statement.
-/

namespace Arche.Lessons.Next.N9Grid.SmallestParallelogram

open Matrix MinusFive Polynomial

/-- The matrix over the rational numbers. -/
abbrev rat (M : Mat) : Matrix (Fin 2) (Fin 2) ℚ := M.map (Int.cast : ℤ → ℚ)

/-- If a matrix over a field is not a multiple of `I`, the entries of `t I - M` have no common divisor
of positive degree: they generate the unit ideal. -/
theorem entries_top {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (h : ∀ a : K, M ≠ a • (1 : Matrix (Fin 2) (Fin 2) K)) :
    Ideal.span {x | ∃ r c : Fin 1 → Fin 2, ((charmatrix M).submatrix r c).det = x} = ⊤ := by
  have key : ∀ u : K, u ≠ 0 → C u ∈ Ideal.span
      {x | ∃ r c : Fin 1 → Fin 2, ((charmatrix M).submatrix r c).det = x} →
      Ideal.span {x | ∃ r c : Fin 1 → Fin 2, ((charmatrix M).submatrix r c).det = x} = ⊤ :=
    fun u hu hm => Ideal.eq_top_of_isUnit_mem _ hm (isUnit_C.2 hu.isUnit)
  by_cases hb : M 0 1 = 0
  · by_cases hc : M 1 0 = 0
    · by_cases hd : M 0 0 = M 1 1
      · refine absurd ?_ (h (M 0 0))
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, hd]
      · refine key (M 1 1 - M 0 0) (sub_ne_zero.2 (Ne.symm hd)) ?_
        have := Ideal.sub_mem _ (entry_mem (charmatrix M) 0 0) (entry_mem (charmatrix M) 1 1)
        rw [charmatrix_apply_eq, charmatrix_apply_eq] at this
        convert this using 1
        rw [C_sub]; ring
    · refine key (-M 1 0) (neg_ne_zero.2 hc) ?_
      have := entry_mem (charmatrix M) 1 0
      rwa [charmatrix_apply_ne _ _ _ (by decide), ← C_neg] at this
  · refine key (-M 0 1) (neg_ne_zero.2 hb) ?_
    have := entry_mem (charmatrix M) 0 1
    rwa [charmatrix_apply_ne _ _ _ (by decide), ← C_neg] at this

/-- Over `ℚ` no such `M` is a multiple of `I`. -/
theorem rat_not_scalar {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) (a : ℚ) :
    rat M ≠ a • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  have h1 := congrFun (congrFun h 1) 0
  simp at h1
  exact c_ne_zero hn hM h1

/-- The characteristic polynomial of `M` is `t² + n`. -/
theorem charpoly_eq {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    (charmatrix (rat M)).det = X ^ 2 + C (n : ℚ) := by
  obtain ⟨h1, h2⟩ := trace_det hn hM
  have h3 : (C (M 0 0 : ℚ) * C (M 0 0 : ℚ) + C (M 0 1 : ℚ) * C (M 1 0 : ℚ) : ℚ[X]) = -C (n : ℚ) := by
    rw [← C_mul, ← C_mul, ← C_add, ← C_neg]
    exact congrArg C (by exact_mod_cast h2)
  rw [det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide),
    charmatrix_apply_ne _ _ _ (by decide)]
  simp only [rat, map_apply, h1, Int.cast_neg, C_neg]
  linear_combination -h3

/-- Step 1. Two integer matrices with the square `-n I` are similar over `ℚ`, because the matrices
with `t` have the same ideals of minors. -/
theorem similar_rat {n : ℤ} (hn : 1 ≤ n) {M M' : Mat} (hM : M * M = (-n) • (1 : Mat))
    (hM' : M' * M' = (-n) • (1 : Mat)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℚ)ˣ, P.val * rat M * P⁻¹.val = rat M' := by
  refine (SimilarMinors.similar_minors.{0, 0} (rat M) (rat M')).1.2 fun k h1 hk => ?_
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · rw [entries_top (rat_not_scalar hn hM), entries_top (rat_not_scalar hn hM')]
  · rw [minors_two, minors_two, charpoly_eq hn hM, charpoly_eq hn hM']

/-- `mod.grid.minus-five.proof`. `A = (0 -5; 1 0)` and `B = (-1 -3; 2 1)` have the square `-5 I`.
Every integer matrix `M` of size two with `M² = -5 I` is similar over `ℤ`, by an integer matrix with
determinant `±1`, to exactly one of them. All these matrices are similar over `ℚ`. -/
theorem minus_five :
    (A * A = (-5 : ℤ) • (1 : Mat) ∧ B * B = (-5 : ℤ) • (1 : Mat)) ∧
    (∀ M : Mat, M * M = (-5 : ℤ) • (1 : Mat) →
      (MinusFive.Similar M A ∧ ¬ MinusFive.Similar M B) ∨ (¬ MinusFive.Similar M A ∧ MinusFive.Similar M B)) ∧
    ∀ M M' : Mat, M * M = (-5 : ℤ) • (1 : Mat) → M' * M' = (-5 : ℤ) • (1 : Mat) →
      ∃ P : (Matrix (Fin 2) (Fin 2) ℚ)ˣ, P.val * rat M * P⁻¹.val = rat M' := by
  refine ⟨⟨A_sq, B_sq⟩, fun M hM => ?_, fun M M' hM hM' => similar_rat (n := 5) (by norm_num) hM hM'⟩
  rcases similar_A_or_B hM with h | h
  · exact Or.inl ⟨h, fun h' => not_similar_A_B (h.symm.trans h')⟩
  · exact Or.inr ⟨fun h' => not_similar_A_B (h'.symm.trans h), h⟩

end Arche.Lessons.Next.N9Grid.SmallestParallelogram
