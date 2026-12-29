import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.QR
open Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
noncomputable section

def columns (B : Mat) (j : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (B.col '' {i : Fin n | i.val < j})

def axes (n j : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((fun i => Pi.single i 1) '' {i : Fin n | i.val < j})

private lemma restrict {B T : Mat} (h : T.BlockTriangular id) (j : ℕ) :
    columns (B * T) j ≤ columns B j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  have eq : (B * T).col i = ∑ l, T l i • B.col l := by
    ext k
    simp [Matrix.col, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [eq]
  apply Submodule.sum_mem
  intro l _
  by_cases hl : l.val < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hz : T l i = 0 := h (show i.val < l.val from lt_of_lt_of_le hi (not_lt.mp hl))
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

private lemma flag {B T : Mat} (h : T.BlockTriangular id) (u : IsUnit (B * T))
    (j : ℕ) : columns B j = (axes n j).map (B * T).mulVecLin := by
  have eq : (axes n j).map (B * T).mulVecLin = columns (B * T) j := by
    rw [axes, Submodule.map_span, Set.image_image, columns]
    have hcol : (fun i => (B * T).mulVecLin (Pi.single i 1)) = (B * T).col :=
      funext (fun i => mulVec_single_one (B * T) i)
    rw [hcol]
  rw [eq]
  refine le_antisymm ?_ (restrict h j)
  have hu := (isUnit_iff_isUnit_det _).mp u
  rw [det_mul] at hu
  let : Invertible T := ((isUnit_iff_isUnit_det T).mpr (isUnit_of_mul_isUnit_right hu)).invertible
  have h' := restrict (B := B * T) (blockTriangular_inv_of_blockTriangular h) j
  rwa [Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one] at h'

def qs (Q : ℕ → Mat) : ℕ → Mat
  | 0 => 1
  | k + 1 => qs Q k * Q k

def rs (R : ℕ → Mat) : ℕ → Mat
  | 0 => 1
  | k + 1 => R k * rs R k

/-- A 0 is the first iterate. No normalization of the diagonal of R is required. -/
theorem m3 (M : Mat) (hu : IsUnit M) (A Q R : ℕ → Mat) (init : A 0 = M)
    (unit : ∀ k, (Q k)ᴴ * Q k = 1) (tri : ∀ k, (R k).BlockTriangular id)
    (fac : ∀ k, A k = Q k * R k) (step : ∀ k, A (k + 1) = R k * Q k) (k : ℕ) :
    M ^ k = qs Q k * rs R k ∧ A k = (qs Q k)⁻¹ * M * qs Q k ∧
    ∀ j, columns (qs Q k) j = (axes n j).map (M ^ k).mulVecLin := by
  have move (l) : M * qs Q l = qs Q l * A l := by
    induction l with
    | zero => simp [qs, init]
    | succ l ih =>
      rw [qs, ← Matrix.mul_assoc, ih, fac l, step l]
      simp only [Matrix.mul_assoc]
  have pow : M ^ k = qs Q k * rs R k := by
    induction k with
    | zero => simp [qs, rs]
    | succ l ih =>
      rw [pow_succ', ih, ← Matrix.mul_assoc, move, fac l, qs, rs]
      simp only [Matrix.mul_assoc]
  have hq : (qs Q k)ᴴ * qs Q k = 1 := by
    clear pow
    induction k with
    | zero => simp [qs]
    | succ l ih =>
      rw [qs, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (qs Q l)ᴴ,
        ih, Matrix.one_mul, unit]
  have ht : (rs R k).BlockTriangular id := by
    clear pow hq
    induction k with
    | zero => exact blockTriangular_one
    | succ l ih => exact (tri l).mul ih
  refine ⟨pow, ?_, ?_⟩
  · rw [inv_eq_left_inv hq, Matrix.mul_assoc, move, ← Matrix.mul_assoc, hq, Matrix.one_mul]
  · intro j
    rw [pow]
    exact flag ht (pow ▸ hu.pow k) j

end
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.QR
