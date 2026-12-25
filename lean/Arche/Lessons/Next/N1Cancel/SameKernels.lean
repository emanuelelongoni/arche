import Arche.Lessons.Next.N1Cancel.OneSided
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Eigenvalues of a product in both orders

The solution of `x.ring.cancel.same-kernels`. For linear maps `a : V → W` and `b : W → V` and a
number `λ ≠ 0` the map `x ↦ a x` goes from the vectors with `b a x = λ x` to the vectors with
`a b y = λ y`, and `y ↦ λ⁻¹ b y` leads back.
-/

namespace Arche.Lessons.Next.N1Cancel.SameKernels

open Module Module.End

section Spaces

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Step 1. If `b a x = λ x`, then `a b (a x) = λ (a x)`. -/
theorem go (a : V →ₗ[K] W) (b : W →ₗ[K] V) {l : K} {x : V} (hx : b (a x) = l • x) :
    a (b (a x)) = l • a x := by
  rw [hx, map_smul]

/-- Step 1. There and back is multiplication by `λ`, which `λ⁻¹` undoes. -/
theorem back (a : V →ₗ[K] W) (b : W →ₗ[K] V) {l : K} (hl : l ≠ 0) {x : V}
    (hx : b (a x) = l • x) : l⁻¹ • b (a x) = x := by
  rw [hx, inv_smul_smul₀ hl]

/-- Step 1. The bijection from `V_λ` to `W_λ`, which is linear, with the inverse `y ↦ λ⁻¹ b y`. -/
def iso (a : V →ₗ[K] W) (b : W →ₗ[K] V) {l : K} (hl : l ≠ 0) :
    eigenspace (b ∘ₗ a) l ≃ₗ[K] eigenspace (a ∘ₗ b) l where
  toFun x := ⟨a x, mem_eigenspace_iff.mpr (go a b (mem_eigenspace_iff.mp x.2))⟩
  map_add' x y := Subtype.ext (map_add a (x : V) y)
  map_smul' c x := Subtype.ext (map_smul a c (x : V))
  invFun y := ⟨l⁻¹ • b y,
    Submodule.smul_mem _ _ (mem_eigenspace_iff.mpr (go b a (mem_eigenspace_iff.mp y.2)))⟩
  left_inv x := Subtype.ext (back a b hl (mem_eigenspace_iff.mp x.2))
  right_inv y := Subtype.ext <| by
    change a (l⁻¹ • b y) = y
    rw [map_smul]
    exact back b a hl (mem_eigenspace_iff.mp y.2)

/-- Step 2. One of the two spaces is `0` exactly if the other is, so the eigenvalues other than `0`
are the same. -/
theorem same_eigenvalues (a : V →ₗ[K] W) (b : W →ₗ[K] V) {l : K} (hl : l ≠ 0) :
    HasEigenvalue (a ∘ₗ b) l ↔ HasEigenvalue (b ∘ₗ a) l := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, not_iff_not, ← Submodule.subsingleton_iff_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot]
  exact (iso a b hl).toEquiv.subsingleton_congr.symm

/-- If the product in one order is `1`, then `0` is not an eigenvalue of it. -/
theorem one_no_zero : ¬ HasEigenvalue (1 : End K V) 0 := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have h1 : x = (0 : K) • x := hx.apply_eq_smul
  exact hx.2 (by rw [h1, zero_smul])

end Spaces

section Example

variable (K : Type*) [Field K]

/-- The column with the entries `1, 0`. -/
def col : Matrix (Fin 2) (Fin 1) K := !![1; 0]

/-- The row with the entries `1, 0`. -/
def row : Matrix (Fin 1) (Fin 2) K := !![1, 0]

theorem row_mul_col : row K * col K = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [row, col, Matrix.mul_apply]

theorem col_mul_row : col K * row K = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [row, col, Matrix.mul_apply]

end Example

open Polynomial in
/-- **x.ring.cancel.same-kernels.solution.** Let `a : V → W` and `b : W → V` be linear and `λ ≠ 0`.
(a) `x ↦ a x` is a bijection from `{x | b a x = λ x}` to `{y | a b y = λ y}`, and `y ↦ λ⁻¹ b y` is
its inverse. (b) `a b` and `b a` have the same eigenvalues other than `0`, and `x ↦ a x` is an
isomorphism of the spaces of eigenvectors. (c) For the column `a` and the row `b` the product `b a`
is `1` and `a b` sends the second unit vector to `0`; for `a = J`, integration of real polynomials
from `0`, and `b = D`, differentiation, `b a = 1` and `a b` sends the constant `1` to `0`. So `0` is
an eigenvalue of `a b` and not of `b a`. -/
theorem sameKernels (K : Type*) [Field K] :
    (∀ (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (a : V →ₗ[K] W) (b : W →ₗ[K] V) (l : K), l ≠ 0 →
      (Set.BijOn a {x | b (a x) = l • x} {y | a (b y) = l • y} ∧
        Set.InvOn (fun y => l⁻¹ • b y) a {x | b (a x) = l • x} {y | a (b y) = l • y}) ∧
      (HasEigenvalue (a ∘ₗ b) l ↔ HasEigenvalue (b ∘ₗ a) l) ∧
      ∃ φ : eigenspace (b ∘ₗ a) l ≃ₗ[K] eigenspace (a ∘ₗ b) l, ∀ x, (φ x : W) = a x) ∧
    (row K * col K = 1 ∧ col K * row K = !![1, 0; 0, 0] ∧
      (col K * row K).mulVec ![0, 1] = 0 ∧
      HasEigenvalue ((col K).mulVecLin ∘ₗ (row K).mulVecLin) 0 ∧
      ¬ HasEigenvalue ((row K).mulVecLin ∘ₗ (col K).mulVecLin) 0) ∧
    ((OneSided.D ∘ₗ OneSided.J = 1 ∧ (OneSided.J ∘ₗ OneSided.D) (1 : ℝ[X]) = 0) ∧
      HasEigenvalue (OneSided.J ∘ₗ OneSided.D) 0 ∧
      ¬ HasEigenvalue (OneSided.D ∘ₗ OneSided.J) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W _ _ _ _ a b l hl
    have hinv : Set.InvOn (fun y => l⁻¹ • b y) a {x | b (a x) = l • x} {y | a (b y) = l • y} := by
      refine ⟨fun x hx => back a b hl hx, fun y hy => ?_⟩
      change a (l⁻¹ • b y) = y
      rw [map_smul]
      exact back b a hl hy
    have hback : Set.MapsTo (fun y => l⁻¹ • b y) {y | a (b y) = l • y} {x | b (a x) = l • x} := by
      intro y hy
      change b (a (l⁻¹ • b y)) = l • l⁻¹ • b y
      rw [map_smul, map_smul, go b a hy, smul_comm]
    exact ⟨⟨hinv.bijOn (fun x hx => go a b hx) hback, hinv⟩, same_eigenvalues a b hl,
      iso a b hl, fun _ => rfl⟩
  · have h0 : (col K * row K).mulVec ![0, 1] = 0 := by
      rw [col_mul_row]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    refine ⟨row_mul_col K, col_mul_row K, h0, ?_, ?_⟩
    · refine hasEigenvalue_of_hasEigenvector (x := ![0, 1]) (hasEigenvector_iff.mpr ⟨?_, ?_⟩)
      · rw [mem_eigenspace_iff, zero_smul, ← Matrix.mulVecLin_mul]
        exact h0
      · intro h
        exact one_ne_zero (congrFun h 1)
    · rw [← Matrix.mulVecLin_mul, row_mul_col, Matrix.mulVecLin_one]
      exact one_no_zero
  · have h1 : OneSided.D ∘ₗ OneSided.J = 1 := OneSided.D_mul_J
    have h0 : (OneSided.J ∘ₗ OneSided.D) (1 : ℝ[X]) = 0 := OneSided.falseProductUnits.1.2.2.1
    refine ⟨⟨h1, h0⟩, ?_, ?_⟩
    · refine hasEigenvalue_of_hasEigenvector (x := 1) (hasEigenvector_iff.mpr ⟨?_, one_ne_zero⟩)
      rw [mem_eigenspace_iff, zero_smul]
      exact h0
    · rw [h1]
      exact one_no_zero

end Arche.Lessons.Next.N1Cancel.SameKernels
