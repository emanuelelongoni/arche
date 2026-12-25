import Arche.Lessons.First.W7Extensions.SumMatrix

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "Finding the equation". That `χ(c) = 0` is taken, as in the reading, from the theorem
of Cayley and Hamilton, applied to the element 1.
-/

open Polynomial Module IntermediateField
open Arche.Lessons.First.W7Extensions

/-- The table of the reading: row `k` holds the coordinates of `c ^ k`. -/
def table : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 1, 1, 0; 5, 0, 0, 2; 0, 11, 9, 0; 49, 0, 0, 20]

/-- An element is a root of the characteristic polynomial of the multiplication by it. -/
theorem root {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : L) :
    aeval c (LinearMap.mulLeft K c).charpoly = 0 := by
  have h := LinearMap.congr_fun (LinearMap.aeval_self_charpoly (LinearMap.mulLeft K c)) 1
  have e : aeval (LinearMap.mulLeft K c) (LinearMap.mulLeft K c).charpoly =
      LinearMap.mulLeft K (aeval c (LinearMap.mulLeft K c).charpoly) :=
    aeval_algHom_apply (Algebra.lmul K L) c _
  rw [e] at h
  simpa using h

/-- The claim `m4`. Here `ℚ⟮√2, √3⟯` is the smallest field that contains `ℚ`, `√2` and `√3`. -/
theorem certificate :
    -- `1, √2, √3, √6` is a basis of `ℚ(√2, √3)`, and the rows of the table are the coordinates of
    -- the powers of `c = √2 + √3` in it
    (∃ (b : Basis (Fin 4) ℚ ℚ⟮√(2 : ℝ), √3⟯) (c : ℚ⟮√(2 : ℝ), √3⟯),
      ((b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2 ∧ (b 2 : ℝ) = √3 ∧ (b 3 : ℝ) = √6) ∧
      (c : ℝ) = √2 + √3 ∧
      (∀ (k : Fin 5) (i : Fin 4), b.repr (c ^ k.val) i = table k i) ∧
      -- the matrix of the multiplication by `c`
      LinearMap.toMatrix b b (LinearMap.mulLeft ℚ c) =
        !![0, 2, 3, 0; 1, 0, 0, 3; 1, 0, 0, 2; 0, 1, 1, 0]) ∧
    -- the last row is ten times the third minus the first, and so `c⁴ = 10c² - 1`
    table 4 = (10 : ℚ) • table 2 - table 0 ∧
    (√2 + √3 : ℝ) ^ 4 = 10 * (√2 + √3) ^ 2 - 1 ∧
    -- the characteristic polynomial of the matrix
    (!![0, 2, 3, 0; 1, 0, 0, 3; 1, 0, 0, 2; 0, 1, 1, 0] : Matrix (Fin 4) (Fin 4) ℚ).charpoly =
      X ^ 4 - 10 * X ^ 2 + 1 ∧
    -- in every finite extension, `c` is a root of the characteristic polynomial of its matrix
    (∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (b : Basis ι K L) (c : L),
      aeval c (LinearMap.toMatrix b b (LinearMap.mulLeft K c)).charpoly = 0) ∧
    -- for a rational number `q` in an extension of degree 4 it is `(X - q)⁴`
    ∀ (L : Type*) [Field L] [Algebra ℚ L], finrank ℚ L = 4 →
      ∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ L) (q : ℚ),
        (LinearMap.toMatrix b b (LinearMap.mulLeft ℚ (algebraMap ℚ L q))).charpoly =
          (X - C q) ^ 4 := by
  have fourth := SumMatrix.root
  refine ⟨?_, ?_, by linear_combination fourth, SumMatrix.charpoly, ?_, ?_⟩
  · obtain ⟨b, h0, h1, h2, h3⟩ := FourNumbers.basis
    refine ⟨b, SumMatrix.s, ⟨h0, h1, h2, h3⟩, rfl, fun k i => ?_, SumMatrix.matrix b h0 h1 h2 h3⟩
    have row : SumMatrix.s ^ k.val = ∑ i, table k i • b i := by
      apply Subtype.ext
      have two := SumMatrix.direct.1
      have three := SumMatrix.cube.1
      have four : (√2 + √3) ^ 4 = 49 + 20 * √(6 : ℝ) := by
        linear_combination fourth + 10 * two
      fin_cases k <;>
        simp [Fin.sum_univ_four, table, h0, h1, h2, h3, SumMatrix.s_val, Algebra.smul_def, two,
          three, four] <;>
        rfl
    rw [row, b.repr_sum_self]
  · ext i
    fin_cases i <;> norm_num [table]
  · intro K L _ _ _ ι _ _ b c
    have : FiniteDimensional K L := b.finiteDimensional_of_finite
    rw [LinearMap.charpoly_toMatrix]
    exact root c
  · intro L _ _ four ι _ _ b q
    obtain ⟨r, hr, h⟩ := Multiplication.step3 b (algebraMap ℚ L q)
    rw [minpoly.eq_X_sub_C, natDegree_X_sub_C, one_mul, four] at hr
    rw [minpoly.eq_X_sub_C, ← hr] at h
    exact h

end Arche.Developments.SumOfTwoRoots.Claim4
