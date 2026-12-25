import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim1

open Filter Topology

/-!
Certificate for the claim `m1` of `dev.lin.invariant.lines.ten-times`, stated in the opening and in
the section "Two lines are enough". The plane is `Fin 2 → ℝ`, and `![x, y]` is the vector `(x, y)`.
-/

/-- What the opening says about `T`: it doubles `(1, -2)` and multiplies `(1, 1)` by `5`. -/
def Given (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) : Prop :=
  T ![1, -2] = ![2, -4] ∧ T ![1, 1] = ![5, 5]

/-- The two given values fix the image of every vector. -/
theorem Given.apply {T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)} (h : Given T) (v : Fin 2 → ℝ) :
    T v = ![4 * v 0 + v 1, 2 * v 0 + 3 * v 1] := by
  have hv : v = ((2 * v 0 + v 1) / 3) • ![1, 1] + ((v 0 - v 1) / 3) • ![1, -2] := by
    ext i
    fin_cases i <;> simp <;> ring
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h.1, h.2]
  ext i
  fin_cases i <;> simp <;> ring

/-- The powers of `T` multiply the two parts by `5 ^ k` and `2 ^ k`. -/
theorem Given.pow_apply {T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)} (h : Given T) (a b : ℝ) (k : ℕ) :
    (T ^ k) (a • ![1, 1] + b • ![1, -2]) =
      (5 ^ k * a) • ![1, 1] + (2 ^ k * b) • ![1, -2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, h.apply]
    ext i
    fin_cases i <;> simp <;> ring

/-- There is exactly one linear map `T` of the plane with `T(1, -2) = (2, -4)` and
`T(1, 1) = (5, 5)`. It has the matrix `(4 1; 2 3)`, it sends `(1, 0)` to `(4, 2)`, and ten times
applied to `(1, 0)` it gives `(6510758, 6509734)`. Every vector is `a(1, 1) + b(1, -2)` for some
`a` and `b`, and then `5^(-k) T^k v` tends to `a(1, 1)`. -/
theorem certificate :
    (∃! T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Given T) ∧
    ∀ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), Given T →
      LinearMap.toMatrix' T = !![4, 1; 2, 3] ∧
      T ![1, 0] = ![4, 2] ∧
      (T ^ 10) ![1, 0] = ![6510758, 6509734] ∧
      (∀ v : Fin 2 → ℝ, ∃ a b : ℝ, v = a • ![1, 1] + b • ![1, -2]) ∧
      ∀ (v : Fin 2 → ℝ) (a b : ℝ), v = a • ![1, 1] + b • ![1, -2] →
        Tendsto (fun k : ℕ => ((5 : ℝ) ^ k)⁻¹ • (T ^ k) v) atTop (𝓝 (a • ![1, 1])) := by
  refine ⟨⟨Matrix.toLin' !![4, 1; 2, 3], ⟨?_, ?_⟩, fun T h => ?_⟩, fun T h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · refine LinearMap.ext fun v => ?_
    rw [h.apply]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j
    rw [LinearMap.toMatrix'_apply, h.apply]
    fin_cases i <;> fin_cases j <;> simp
  · rw [h.apply]
    simp
  · have h0 : (![1, 0] : Fin 2 → ℝ) = (2 / 3 : ℝ) • ![1, 1] + (1 / 3 : ℝ) • ![1, -2] := by
      ext i
      fin_cases i <;> simp <;> norm_num
    rw [h0, h.pow_apply]
    ext i
    fin_cases i <;> simp <;> norm_num
  · intro v
    refine ⟨(2 * v 0 + v 1) / 3, (v 0 - v 1) / 3, ?_⟩
    ext i
    fin_cases i <;> simp <;> ring
  · rintro v a b rfl
    have hlim : Tendsto (fun k : ℕ => a • (![1, 1] : Fin 2 → ℝ) +
        ((2 / 5 : ℝ) ^ k * b) • ![1, -2]) atTop
        (𝓝 (a • ![1, 1] + ((0 : ℝ) * b) • ![1, -2])) :=
      tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num)).mul_const b).smul_const _)
    rw [zero_mul, zero_smul, add_zero] at hlim
    refine hlim.congr fun k => ?_
    have h5 : (5 : ℝ) ^ k ≠ 0 := by positivity
    rw [h.pow_apply, smul_add, smul_smul, smul_smul, div_pow]
    congr 2
    · field_simp
    · field_simp

end Arche.Developments.TenTimes.Claim1
