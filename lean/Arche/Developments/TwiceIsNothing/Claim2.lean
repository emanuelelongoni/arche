import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim2

open Module.End Polynomial

/-!
Certificate for the claim `m2` of `dev.lin.invariant.diagonal.twice-is-nothing`: the two examples
of the section "Is there room enough?".
-/

/-- The operator `(x, y) ↦ (x + y, y)`, the shear, over any field. -/
noncomputable def shear (K : Type*) [Field K] : Module.End K (Fin 2 → K) :=
  Matrix.mulVecLin !![1, 1; 0, 1]

/-- The operator `(x, y) ↦ (y, -x)`, a quarter turn of the real plane. -/
noncomputable def turn : Module.End ℝ (Fin 2 → ℝ) := Matrix.mulVecLin !![0, 1; -1, 0]

/-- The formula of the shear. -/
theorem shear_apply {K : Type*} [Field K] (v : Fin 2 → K) :
    shear K v = ![v 0 + v 1, v 1] := by
  ext i
  fin_cases i <;> simp [shear, dotProduct, Fin.sum_univ_two]

/-- The formula of the quarter turn. -/
theorem turn_apply (v : Fin 2 → ℝ) : turn v = ![v 1, -v 0] := by
  ext i
  fin_cases i <;> simp [turn, dotProduct, Fin.sum_univ_two]

/-- The shear multiplies `v` by `c` exactly if `v = 0`, or `c = 1` and the second coordinate
is `0`. -/
theorem shear_eq_smul_iff {K : Type*} [Field K] (c : K) (v : Fin 2 → K) :
    shear K v = c • v ↔ v = 0 ∨ c = 1 ∧ v 1 = 0 := by
  rw [shear_apply]
  constructor
  · intro h
    have h0 : v 0 + v 1 = c * v 0 := by simpa using congrFun h 0
    have h1 : v 1 = c * v 1 := by simpa using congrFun h 1
    have h2 : v 1 = 0 := by
      by_contra hv
      have hc : c = 1 := mul_right_cancel₀ hv (by rw [one_mul, ← h1])
      rw [hc, one_mul] at h0
      exact hv (by linear_combination h0)
    by_cases hv : v 0 = 0
    · left
      ext i
      fin_cases i
      · exact hv
      · exact h2
    · right
      refine ⟨mul_right_cancel₀ hv ?_, h2⟩
      linear_combination -h0 + h2
  · rintro (rfl | ⟨rfl, h⟩)
    · ext i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp [h]

/-- The claim `m2`. -/
theorem certificate :
    -- the shear over every field
    (∀ (K : Type*) [Field K],
      (∀ x y : K, shear K ![x, y] = ![x + y, y]) ∧
      (shear K).charpoly = (X - 1) ^ 2 ∧
      (∀ c : K, HasEigenvalue (shear K) c ↔ c = 1) ∧
      Module.finrank K (eigenspace (shear K) 1) = 1) ∧
    -- the quarter turn over the reals
    ((∀ x y : ℝ, turn ![x, y] = ![y, -x]) ∧
      turn.charpoly = X ^ 2 + 1 ∧
      ∀ c : ℝ, ¬ HasEigenvalue turn c) := by
  refine ⟨fun K _ => ⟨fun x y => by simp [shear_apply], ?_, fun c => ⟨fun h => ?_, ?_⟩, ?_⟩,
    fun x y => by simp [turn_apply], ?_, fun c h => ?_⟩
  · rw [shear, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact (((shear_eq_smul_iff c v).1 hv.apply_eq_smul).resolve_left hv.2).1
  · rintro rfl
    refine hasEigenvalue_of_hasEigenvector (x := ![1, 0]) ⟨?_, fun h => ?_⟩
    · rw [mem_eigenspace_iff, shear_eq_smul_iff]
      simp
    · simpa using congrFun h 0
  · refine finrank_eq_one_iff'.2 ⟨⟨![1, 0], ?_⟩, fun h => ?_, fun ⟨w, hw⟩ => ⟨w 0, ?_⟩⟩
    · rw [mem_eigenspace_iff, shear_eq_smul_iff]
      simp
    · simpa using congrFun (congrArg Subtype.val h) 0
    · rw [mem_eigenspace_iff, shear_eq_smul_iff] at hw
      have h1 : w 1 = 0 := by
        rcases hw with rfl | hw
        · rfl
        · exact hw.2
      ext i
      fin_cases i <;> simp [h1]
  · rw [turn, Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h := hv.apply_eq_smul
    rw [turn_apply] at h
    have h0 : v 1 = c * v 0 := by simpa using congrFun h 0
    have h1 : -v 0 = c * v 1 := by simpa using congrFun h 1
    have h2 : v 0 = 0 := by
      have h3 : (c ^ 2 + 1) * v 0 = 0 := by linear_combination -c * h0 - h1
      exact (mul_eq_zero.1 h3).resolve_left (by positivity)
    refine hv.2 ?_
    ext i
    fin_cases i
    · exact h2
    · simpa [h2] using h0

end Arche.Developments.TwiceIsNothing.Claim2
