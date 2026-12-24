import Arche.Lessons.LatticePaths.SharedB
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Arche.Lessons.LatticePaths.HankelCutting
open SharedB Matrix

/-- `B i k` is the number of the paths with `2i+e` steps from `0` to `2k+e`. The first step of the
proof has `e = 0`, the second one has `e = 1` (there `B` is called `B'`). -/
noncomputable def B (e n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i k => (number (2*i+e) 0 (2*k+e) : ℚ)

/-- Two parts of a path are put together. -/
def glue {n m m' : ℕ} (c : Fin n → ℕ) :
    (Σ k, Path m 0 (c k) × Path m' (c k) 0) → Path (m+m') 0 0 :=
  fun p => ⟨p.2.1.1 ++ p.2.2.1, by simp [p.2.1.2.1, p.2.2.2.1],
    stays_append.mpr ⟨_, p.2.1.2.2, p.2.2.2.2⟩⟩

/-- Cut a path after `2i+e` steps. The height there is `2k+e` for exactly one `k`, and `k < n`. -/
lemma glue_bijective {e n : ℕ} (he : e ≤ 1) (i j : Fin n) :
    Function.Bijective (glue (m := 2*i+e) (m' := 2*j+e) fun k : Fin n => 2*(k : ℕ)+e) := by
  constructor
  · rintro ⟨k, ⟨x, lx, a⟩, ⟨y, ly, b⟩⟩ ⟨k', ⟨x', lx', a'⟩, ⟨y', ly', b'⟩⟩ h
    obtain ⟨rfl, rfl⟩ := List.append_inj (congrArg Subtype.val h) (lx.trans lx'.symm)
    obtain rfl : k = k' := Fin.ext (by
      have : 2*(k : ℕ)+e = 2*k'+e := stays_end a a'
      omega)
    rfl
  · rintro ⟨z, lz, a⟩
    obtain ⟨u, b, c⟩ := stays_append.mp ((List.take_append_drop (2*i+e) z).symm ▸ a)
    have lx : (z.take (2*i+e)).length = 2*i+e := by rw [List.length_take]; omega
    have := stays_height b
    rw [lx] at this
    obtain ⟨k, rfl⟩ : ∃ k, u = 2*k+e := ⟨(u-e)/2, by omega⟩
    exact ⟨⟨⟨k, by omega⟩, ⟨_, lx, b⟩, ⟨_, by simp [lz], c⟩⟩,
      Subtype.ext (List.take_append_drop _ _)⟩

/-- The second part is read backwards. So the matrix is `B Bᵀ`. -/
lemma factorisation {e : ℕ} (he : e ≤ 1) (n : ℕ) :
    (of fun i j : Fin n => cat (i+j+e)) = B e n * (B e n)ᵀ := by
  ext i j
  refine Eq.trans ?_ (Matrix.mul_apply (M := B e n) (N := (B e n)ᵀ)).symm
  rw [of_apply, ← number_catalan, show 2*((i : ℕ)+j+e) = (2*i+e) + (2*j+e) by ring, number,
    ← Nat.card_eq_of_bijective _ (glue_bijective he i j), Nat.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_prod, transpose_apply, B, of_apply, of_apply, number_back (2*j+e) 0]
  push_cast [number]
  rfl

/-- `B` is triangular with ones on the diagonal. -/
lemma det_B (e n : ℕ) : (B e n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · exact Finset.prod_eq_one fun i _ => by simp [B, number_top]
  · intro i k (h : i < k)
    have : (i : ℕ) < k := h
    simp [B, number_zero (m := 2*i+e) (h := 0) (k := 2*k+e) (by omega) (by omega)]

lemma determinant {e : ℕ} (he : e ≤ 1) (n : ℕ) :
    (of fun i j : Fin n => cat (i+j+e)).det = 1 := by
  rw [factorisation he, det_mul, det_transpose, det_B, one_mul]

/-- comb.paths.hankel.proof-by-cutting. Both determinants, with `C_n = binom(2n, n)/(n+1)`, and the
two examples of the statement. -/
theorem hankel :
    (∀ n : ℕ, 1 ≤ n →
      (of fun i j : Fin n => ((2*((i : ℕ)+j)).choose (i+j) / ((i+j : ℕ)+1) : ℚ)).det = 1 ∧
      (of fun i j : Fin n => ((2*((i : ℕ)+j+1)).choose (i+j+1) / ((i+j+1 : ℕ)+1) : ℚ)).det = 1) ∧
    !![(1 : ℚ), 1, 2; 1, 2, 5; 2, 5, 14].det = 1 ∧
    !![(1 : ℚ), 2, 5; 2, 5, 14; 5, 14, 42].det = 1 := by
  have main : ∀ n : ℕ,
      (of fun i j : Fin n => ((2*((i : ℕ)+j)).choose (i+j) / ((i+j : ℕ)+1) : ℚ)).det = 1 ∧
      (of fun i j : Fin n => ((2*((i : ℕ)+j+1)).choose (i+j+1) / ((i+j+1 : ℕ)+1) : ℚ)).det = 1 :=
    fun n => ⟨determinant (e := 0) (by omega) n, determinant (e := 1) le_rfl n⟩
  refine ⟨fun n _ => main n, ?_, ?_⟩
  · refine (congrArg det ?_).trans (main 3).1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Nat.choose]
  · refine (congrArg det ?_).trans (main 3).2
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Nat.choose]

end Arche.Lessons.LatticePaths.HankelCutting
