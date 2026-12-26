import Arche.Lessons.Next.N9Grid.MinusFive

/-!
# Integer matrices with the square `-1`, `-3`, `-n`

`x.mod.grid.small-squares.solution`, by the reduction in the proof of `mod.grid.minus-five`.
-/

namespace Arche.Lessons.Next.N9Grid.SmallSquares

open Matrix MinusFive

/-- The matrix `(r b; m -r)` with `r² + b m = -n`, where `b` is determined by `m` and `r`. -/
def normal (n : ℤ) (x : ℤ × ℤ) : Mat := !![x.2, -(x.2 ^ 2 + n) / x.1; x.1, -x.2]

/-- Step 1. Every class contains a matrix `(r b; m -r)` with `3 m² ≤ 4 n` and `-m/2 ≤ r < m/2`. -/
theorem step1 {n : ℤ} (hn : 1 ≤ n) {M : Mat} (hM : M * M = (-n) • (1 : Mat)) :
    ∃ r b m : ℤ, Similar M !![r, b; m, -r] ∧ 1 ≤ m ∧ -m ≤ 2 * r ∧ 2 * r < m ∧ m ≤ -b ∧
      r ^ 2 + b * m = -n ∧ 3 * m ^ 2 ≤ 4 * n := by
  obtain ⟨r, b, m, hs, hm, h1, h2, hb, h⟩ := reduction hn hM
  exact ⟨r, b, m, hs, hm, h1, h2, hb, h, bound hm h1 h2 hb h⟩

/-- Part (c): there are finitely many such `m` and `r`, and `b` is determined by them. -/
theorem finite_list {n : ℤ} (hn : 1 ≤ n) :
    ∃ L : Finset Mat, ∀ M : Mat, M * M = (-n) • (1 : Mat) → ∃ N ∈ L, Similar M N := by
  classical
  refine ⟨((Finset.Icc 1 (2 * n)) ×ˢ (Finset.Icc (-(2 * n)) (2 * n))).image (normal n),
    fun M hM => ?_⟩
  obtain ⟨r, b, m, hs, hm, h1, h2, -, h, hbd⟩ := step1 hn hM
  have hm' : m ≤ 2 * n := by nlinarith
  have hb : -(r ^ 2 + n) / m = b := by
    rw [show -(r ^ 2 + n) = b * m by linarith]
    exact Int.mul_ediv_cancel _ (by omega)
  refine ⟨_, Finset.mem_image.2 ⟨(m, r), ?_, rfl⟩, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Icc]; omega
  · simpa only [normal, hb] using hs

/-- The matrix for the square `-1`. -/
def J : Mat := !![0, -1; 1, 0]

/-- The first matrix with the square `-3 I`. -/
def N₁ : Mat := !![0, -3; 1, 0]

/-- The second matrix with the square `-3 I`. -/
def N₂ : Mat := !![-1, -2; 2, 1]

/-- Step 2. For `n = 1` there is one matrix. -/
theorem similar_J {M : Mat} (hM : M * M = (-1 : ℤ) • (1 : Mat)) : Similar M J := by
  obtain ⟨r, b, m, hs, hm, h1, h2, -, h, hbd⟩ := step1 (n := 1) le_rfl hM
  obtain rfl : m = 1 := by nlinarith
  obtain rfl : r = 0 := by omega
  obtain rfl : b = -1 := by linarith
  exact hs

/-- Step 3. For `n = 3` there are two matrices. -/
theorem similar_N₁_or_N₂ {M : Mat} (hM : M * M = (-3 : ℤ) • (1 : Mat)) :
    Similar M N₁ ∨ Similar M N₂ := by
  obtain ⟨r, b, m, hs, hm, h1, h2, -, h, hbd⟩ := step1 (n := 3) (by norm_num) hM
  have hm2 : m ≤ 2 := by nlinarith
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · obtain rfl : r = 0 := by omega
    obtain rfl : b = -3 := by linarith
    exact Or.inl hs
  · obtain rfl | rfl : r = -1 ∨ r = 0 := by omega
    · obtain rfl : b = -2 := by linarith
      exact Or.inr hs
    · omega

/-- Step 3. All entries of `N₂ + I` are even, so those of `P (N₂ + I) P⁻¹ = P N₂ P⁻¹ + I` are, and
those of `N₁ + I` are not. -/
theorem not_similar_N₁_N₂ : ¬ Similar N₁ N₂ := by
  intro h
  obtain ⟨P, hP, h⟩ := h.symm
  have he : N₂ + 1 = (2 : ℤ) • (!![0, -1; 1, 1] : Mat) := by decide
  have h2 : N₁ + 1 = (2 : ℤ) • (P * !![0, -1; 1, 1] * P⁻¹) := by
    calc N₁ + 1 = P * (N₂ + 1) * P⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_one, mul_nonsing_inv _ (isUnit_det hP)]
      _ = _ := by rw [he, Matrix.mul_smul, Matrix.smul_mul]
  have h3 := congrFun (congrFun h2 0) 0
  rw [Matrix.smul_apply] at h3
  simp only [N₁, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul] at h3
  simp at h3
  omega

/-- `x.mod.grid.small-squares.solution`. (a) All integer matrices with the square `-I` are similar
over `ℤ`. (b) Every one with the square `-3 I` is similar to exactly one of `N₁` and `N₂`, which have
this square. (c) For every `n ≥ 1` a finite list of matrices with the square `-n I` meets every
class. -/
theorem small_squares :
    (∀ M M' : Mat, M * M = -1 → M' * M' = -1 → Similar M M') ∧
    ((N₁ * N₁ = (-3 : ℤ) • (1 : Mat) ∧ N₂ * N₂ = (-3 : ℤ) • (1 : Mat)) ∧
      ∀ M : Mat, M * M = (-3 : ℤ) • (1 : Mat) →
        (Similar M N₁ ∧ ¬ Similar M N₂) ∨ (¬ Similar M N₁ ∧ Similar M N₂)) ∧
    (∀ n : ℤ, 1 ≤ n → ∃ L : Finset Mat, (∀ N ∈ L, N * N = (-n) • (1 : Mat)) ∧
      ∀ M : Mat, M * M = (-n) • (1 : Mat) → ∃ N ∈ L, Similar M N) := by
  classical
  refine ⟨fun M M' h h' => ?_, ⟨⟨by decide, by decide⟩, fun M hM => ?_⟩, fun n hn => ?_⟩
  · exact (similar_J (by simpa using h)).trans (similar_J (by simpa using h')).symm
  · rcases similar_N₁_or_N₂ hM with h | h
    · exact Or.inl ⟨h, fun h' => not_similar_N₁_N₂ (h.symm.trans h')⟩
    · exact Or.inr ⟨fun h' => not_similar_N₁_N₂ (h'.symm.trans h), h⟩
  · obtain ⟨L, hL⟩ := finite_list hn
    refine ⟨L.filter fun N => N * N = (-n) • (1 : Mat), fun N hN => (Finset.mem_filter.1 hN).2,
      fun M hM => ?_⟩
    obtain ⟨N, hN, hs⟩ := hL M hM
    exact ⟨N, Finset.mem_filter.2 ⟨hN, square_of_similar hs hM⟩, hs⟩

end Arche.Lessons.Next.N9Grid.SmallSquares
