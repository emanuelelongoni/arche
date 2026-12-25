import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim2

open Matrix

/-!
Certificate for the claim `m2` of `dev.lin.invariant.field.quarter-turn`, stated in the section
"What a real operator keeps". The real matrix `A` acts on complex columns as `A.map (↑)`.
-/

variable {n : Type*}

/-- The complex column `u + i w` of two real columns. -/
noncomputable def join (u w : n → ℝ) : n → ℂ := fun j => (u j : ℂ) + Complex.I * (w j : ℂ)

/-- The real matrix takes `u + i w` to `A u + i A w`. -/
theorem mulVec_join [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) :
    A.map (fun x : ℝ => (x : ℂ)) *ᵥ join u w = join (A *ᵥ u) (A *ᵥ w) := by
  funext i
  simp only [mulVec, dotProduct, join, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Two complex columns are equal exactly when their real and imaginary parts are. -/
theorem join_inj (u w u' w' : n → ℝ) : join u w = join u' w' ↔ u = u' ∧ w = w' := by
  simp [join, funext_iff, Complex.ext_iff, forall_and]

/-- `(a + b i)(u + i w) = (a u - b w) + i (b u + a w)`. -/
theorem smul_join (a b : ℝ) (u w : n → ℝ) :
    ((a : ℂ) + b * Complex.I) • join u w = join (a • u - b • w) (b • u + a • w) := by
  funext j
  simp only [join, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  push_cast
  linear_combination (b * w j : ℂ) * Complex.I_mul_I

/-- The two real equations. -/
theorem parts [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) (a b : ℝ) :
    A.map (fun x : ℝ => (x : ℂ)) *ᵥ join u w = ((a : ℂ) + b * Complex.I) • join u w ↔
      A *ᵥ u = a • u - b • w ∧ A *ᵥ w = b • u + a • w := by
  rw [mulVec_join, smul_join, join_inj]

/-- For `b ≠ 0` the real and the imaginary part of the eigenvector are independent. -/
theorem independent [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) (a b : ℝ)
    (hu : A *ᵥ u = a • u - b • w) (hw : A *ᵥ w = b • u + a • w) (hb : b ≠ 0)
    (h0 : join u w ≠ 0) : LinearIndependent ℝ ![u, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 : A *ᵥ (s • u + t • w) = 0 := by rw [h, mulVec_zero]
  rw [mulVec_add, mulVec_smul, mulVec_smul, hu, hw] at h1
  have h2 : b • (t • u - s • w) = 0 := by
    linear_combination (norm := module) h1 - a • h
  have h3 := (smul_eq_zero.1 h2).resolve_left hb
  by_contra hst
  have hpos : s ^ 2 + t ^ 2 ≠ 0 := by
    intro hz
    exact hst ⟨by nlinarith [sq_nonneg s, sq_nonneg t], by nlinarith [sq_nonneg s, sq_nonneg t]⟩
  have hu0 : (s ^ 2 + t ^ 2) • u = 0 := by linear_combination (norm := module) s • h + t • h3
  have hw0 : (s ^ 2 + t ^ 2) • w = 0 := by linear_combination (norm := module) t • h - s • h3
  apply h0
  rw [(smul_eq_zero.1 hu0).resolve_left hpos, (smul_eq_zero.1 hw0).resolve_left hpos]
  funext j
  simp [join]

/-- Let `A` be a real square matrix, `u` and `w` real columns, `a` and `b` real numbers. Then
`A(u + iw) = (a + bi)(u + iw)` exactly if `Au = au - bw` and `Aw = bu + aw`. If this holds, `b ≠ 0`
and `u + iw ≠ 0`, then `u` and `w` are linearly independent. -/
theorem certificate {n : Type*} [Fintype n] (A : Matrix n n ℝ) (u w : n → ℝ) (a b : ℝ) :
    (A.map (fun x : ℝ => (x : ℂ)) *ᵥ (fun j => (u j : ℂ) + Complex.I * (w j : ℂ)) =
        ((a : ℂ) + b * Complex.I) • (fun j => (u j : ℂ) + Complex.I * (w j : ℂ)) ↔
      A *ᵥ u = a • u - b • w ∧ A *ᵥ w = b • u + a • w) ∧
    (A.map (fun x : ℝ => (x : ℂ)) *ᵥ (fun j => (u j : ℂ) + Complex.I * (w j : ℂ)) =
        ((a : ℂ) + b * Complex.I) • (fun j => (u j : ℂ) + Complex.I * (w j : ℂ)) →
      b ≠ 0 → (fun j => (u j : ℂ) + Complex.I * (w j : ℂ)) ≠ 0 →
      LinearIndependent ℝ ![u, w]) :=
  ⟨parts A u w a b, fun h hb h0 =>
    independent A u w a b ((parts A u w a b).1 h).1 ((parts A u w a b).1 h).2 hb h0⟩

end Arche.Developments.QuarterTurn.Claim2
