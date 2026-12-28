import Arche.Lessons.Next.N9Grid.MinusFive

/-!
# An integer matrix that is not similar to its transpose

`mod.grid.false-transpose.witness`, with the form `q_M(v) = det(v, Mv)` of `mod.grid.minus-five`.
-/

namespace Arche.Lessons.Next.N9Grid.FalseTranspose

open Matrix MinusFive

/-- The example. -/
def C : Mat := !![0, -3; 2, 1]

theorem q_C (v : Fin 2 → ℤ) : q C v = 2 * v 0 ^ 2 + v 0 * v 1 + 3 * v 1 ^ 2 := by
  rw [q_eq]; simp [C]

theorem q_Ct (v : Fin 2 → ℤ) : q Cᵀ v = -3 * v 0 ^ 2 + v 0 * v 1 - 2 * v 1 ^ 2 := by
  rw [q_eq]; simp [C, Matrix.transpose_apply]

/-- `q'(x, y) = -q_{Cᵀ}(x, y) = q_C(y, -x)`. -/
theorem q'_eq (v : Fin 2 → ℤ) : -q Cᵀ v = q C ![v 1, -v 0] := by
  rw [q_Ct, q_C]; simp; ring

theorem eight_q_C (v : Fin 2 → ℤ) : 8 * q C v = (4 * v 0 + v 1) ^ 2 + 23 * v 1 ^ 2 := by
  rw [q_C]; ring

theorem q_C_nonneg (v : Fin 2 → ℤ) : 0 ≤ q C v := by
  have := eight_q_C v
  nlinarith [sq_nonneg (4 * v 0 + v 1), sq_nonneg (v 1)]

theorem q_C_pos {v : Fin 2 → ℤ} (hv : v ≠ 0) : 0 < q C v := by
  refine lt_of_le_of_ne (q_C_nonneg v) fun h => hv ?_
  have h8 := eight_q_C v
  rw [← h] at h8
  have hy : v 1 = 0 := by
    have : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (4 * v 0 + v 1), sq_nonneg (v 1)]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hx : v 0 = 0 := by
    rw [hy] at h8
    have : v 0 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  ext i; fin_cases i <;> simp [hx, hy]

/-- Step 1. If `P C P⁻¹ = Cᵀ`, then `det P = -1`, and `q'(Pv) = q_C(v)`. -/
theorem step1 {P : Mat} (hP : P.det = 1 ∨ P.det = -1) (h : P * C = Cᵀ * P) :
    P.det = -1 ∧ ∀ v, -q Cᵀ (P *ᵥ v) = q C v := by
  have hdet : P.det = -1 := by
    refine hP.resolve_left fun h1 => ?_
    have h2 := q_conj h ![1, 0]
    rw [h1, one_mul] at h2
    have h3 : 0 < q C ![1, 0] := q_C_pos fun h => by simpa using congrFun h 0
    have h4 := q'_eq (P *ᵥ ![1, 0])
    have h5 := q_C_nonneg ![(P *ᵥ ![1, 0]) 1, -(P *ᵥ ![1, 0]) 0]
    omega
  exact ⟨hdet, fun v => by rw [q_conj h, hdet]; ring⟩

/-- The value of `y` when `(4x + y)² + 23 y²` is small. -/
theorem y_small {x y : ℤ} (h : (4 * x + y) ^ 2 + 23 * y ^ 2 ≤ 24) : y = 0 ∨ y = 1 ∨ y = -1 := by
  have h1 : y < 2 := by nlinarith [sq_nonneg (4 * x + y)]
  have h2 : -2 < y := by nlinarith [sq_nonneg (4 * x + y)]
  omega

/-- `q_C` has the value `2` only at `±(1, 0)`. -/
theorem q_C_two {v : Fin 2 → ℤ} (h : q C v = 2) : (v 0 = 1 ∨ v 0 = -1) ∧ v 1 = 0 := by
  have h8 := eight_q_C v
  rw [h] at h8
  have hy : v 1 = 0 := by
    rcases y_small (by linarith : (4 * v 0 + v 1) ^ 2 + 23 * v 1 ^ 2 ≤ 24) with h0 | h0 | h0
    · exact h0
    all_goals
      rw [h0] at h8
      nlinarith [sq_nonneg (4 * v 0 + v 1)]
  rw [hy] at h8
  exact ⟨sq_eq_one_iff.1 (by linarith), hy⟩

/-- `q_C` has the value `3` only at `±(0, 1)`. -/
theorem q_C_three {v : Fin 2 → ℤ} (h : q C v = 3) : v 0 = 0 ∧ (v 1 = 1 ∨ v 1 = -1) := by
  have h8 := eight_q_C v
  rw [h] at h8
  rcases y_small (by linarith : (4 * v 0 + v 1) ^ 2 + 23 * v 1 ^ 2 ≤ 24) with h0 | h0 | h0
  · rw [h0] at h8
    have : 2 * v 0 ^ 2 = 3 := by linarith
    omega
  all_goals
    rw [h0] at h8
    have h1 : v 0 * (2 * v 0 + v 1) = 0 := by rw [h0]; linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨h2, by omega⟩
    · omega

/-- Step 2. `P` is `(0 ε; ε 0)` with `ε = ±1`. -/
theorem step2 {P : Mat} (hdet : P.det = -1) (hq : ∀ v, -q Cᵀ (P *ᵥ v) = q C v) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ P = !![0, ε; ε, 0] := by
  have h1 := hq ![1, 0]
  have h2 := hq ![0, 1]
  rw [q'_eq] at h1 h2
  obtain ⟨a, b⟩ := q_C_two (h1.trans (by rw [q_C]; simp))
  obtain ⟨c, d⟩ := q_C_three (h2.trans (by rw [q_C]; simp))
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a b c d
  rw [det_fin_two, b, c] at hdet
  have he : P 0 1 = P 1 0 := by
    rcases a with a | a <;> rw [a] at hdet ⊢ <;> linarith
  refine ⟨P 1 0, a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b, c, he]

/-- Step 3. The vector `(1, 1)` gives a contradiction. -/
theorem not_similar_transpose : ¬ Similar C Cᵀ := by
  intro h
  obtain ⟨P, hP, h⟩ := similar_iff.1 h
  obtain ⟨hdet, hq⟩ := step1 hP h
  obtain ⟨ε, hε, rfl⟩ := step2 hdet hq
  have h6 : q C ![1, 1] = 6 := by rw [q_C]; simp
  have h11 : !![0, ε; ε, 0] *ᵥ ![1, 1] = ![ε, ε] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h4 : -q Cᵀ ![ε, ε] = 4 := by
    rw [q_Ct]; rcases hε with rfl | rfl <;> simp
  have := hq ![1, 1]
  rw [h11, h4, h6] at this
  omega

/-- `mod.grid.false-transpose.witness`. The claim that every square integer matrix `C` has an integer
matrix `P` with determinant `±1` and `P C P⁻¹ = Cᵀ` is false, already in size two, for
`C = (0 -3; 2 1)`. -/
theorem false_transpose :
    (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℤ, (P.det = 1 ∨ P.det = -1) ∧ P * C * P⁻¹ = Cᵀ) ∧
    ¬ ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ),
      ∃ P : Matrix (Fin n) (Fin n) ℤ, (P.det = 1 ∨ P.det = -1) ∧ P * C * P⁻¹ = Cᵀ :=
  ⟨not_similar_transpose, fun h => not_similar_transpose (h 2 C)⟩

end Arche.Lessons.Next.N9Grid.FalseTranspose
