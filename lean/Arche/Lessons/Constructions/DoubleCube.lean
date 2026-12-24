import Arche.Lessons.Constructions.Fold

/-! The cube is doubled by one fold. -/

noncomputable section
namespace Arche.Lessons.Constructions.DoubleCube

open Fold Module EuclideanGeometry
open scoped InnerProductSpace

/-- The cube root of two. -/
def r : ℝ := (2 : ℝ) ^ (1/3 : ℝ)

lemma r_cube : r^3 = 2 := (cube_root r).mpr rfl

lemma r_bounds : 1.2599 < r ∧ r < 1.25995 := by
  constructor
  · by_contra! h
    have := (Odd.strictMono_pow (by decide : Odd 3)).monotone h
    norm_num [r_cube] at this
  · by_contra! h
    have := (Odd.strictMono_pow (by decide : Odd 3)).monotone h
    norm_num [r_cube] at this

/-- geo.constructions.eg-double-cube. The only fold, the two images with the check by midpoints and
perpendicular vectors, and the reading of the result. -/
theorem doubleCube :
    (∀ ℓ, IsFold 0 0 (-2) ℓ ↔ ℓ = slopeLine r (-r^2)) ∧
    (∀ z : Plane, z ∈ slopeLine r (-r^2) ↔ z 1 = r * z 0 - r^2) ∧
    (reflection (slopeLine r (-r^2)) !₂[0, 1] = !₂[2 * r, -1] ∧
      midpoint ℝ (!₂[0, 1] : Plane) !₂[2 * r, -1] = !₂[r, 0] ∧
      !₂[r, 0] ∈ slopeLine r (-r^2) ∧
      (!₂[2 * r, -1] - !₂[0, 1] : Plane) = !₂[2 * r, -2] ∧
      ⟪(!₂[2 * r, -2] : Plane), !₂[1, r]⟫_ℝ = 0) ∧
    (reflection (slopeLine r (-r^2)) !₂[-2, 0] = !₂[2, -2 * r^2] ∧
      midpoint ℝ (!₂[-2, 0] : Plane) !₂[2, -2 * r^2] = !₂[0, -r^2] ∧
      !₂[0, -r^2] ∈ slopeLine r (-r^2) ∧
      (!₂[2, -2 * r^2] - !₂[-2, 0] : Plane) = !₂[4, -2 * r^2] ∧
      ⟪(!₂[4, -2 * r^2] : Plane), !₂[1, r]⟫_ℝ = 0) ∧
    (slopeLine r (-r^2)).direction = ℝ ∙ (!₂[1, r] : Plane) ∧
    (∀ x : ℝ, !₂[x, 0] ∈ slopeLine r (-r^2) ↔ x = r) ∧
    r^3 = 2 * 1^3 ∧ 1.2599 < r ∧ r < 1.26 ∧ 2.5198 < 2 * r ∧ 2 * r < 2.5199 := by
  have h3 := r_cube
  obtain ⟨lo, hi⟩ := r_bounds
  have m1 : midpoint ℝ (!₂[0, 1] : Plane) !₂[2 * r, -1] = !₂[r, 0] := by
    rw [midpoint_eq_smul_add]
    apply plane_ext <;> simp
  have m2 : midpoint ℝ (!₂[-2, 0] : Plane) !₂[2, -2 * r^2] = !₂[0, -r^2] := by
    rw [midpoint_eq_smul_add]
    apply plane_ext <;> simp
  have on1 : !₂[r, 0] ∈ slopeLine r (-r^2) := by rw [mem_slopeLine]; simp; ring
  have on2 : !₂[0, -r^2] ∈ slopeLine r (-r^2) := by rw [mem_slopeLine]; simp
  have o1 : ⟪(!₂[2 * r, -2] : Plane), !₂[1, r]⟫_ℝ = 0 := by rw [inner_eq]; simp
  have o2 : ⟪(!₂[4, -2 * r^2] : Plane), !₂[1, r]⟫_ℝ = 0 := by
    rw [inner_eq]; simp; linear_combination (-2) * h3
  refine ⟨beloch.2.2.2.1.2, fun z => by rw [mem_slopeLine, sub_eq_add_neg],
    ⟨?_, m1, on1, ?_, o1⟩, ⟨?_, m2, on2, ?_, o2⟩, slopeLine_direction _ _, ?_,
    by rw [h3]; norm_num, lo, by linarith, by linarith, by linarith⟩
  · apply mirror
    · rw [m1]; exact on1
    · rw [m1, slopeLine_direction, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq]
      simp
  · apply plane_ext <;> simp; norm_num
  · apply mirror
    · rw [m2]; exact on2
    · rw [m2, slopeLine_direction, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq]
      simp; linear_combination h3
  · apply plane_ext <;> simp; norm_num
  · intro x
    have pos : r ≠ 0 := by linarith
    rw [mem_slopeLine]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    constructor
    · intro h
      apply mul_left_cancel₀ pos
      linarith
    · rintro rfl; ring

end Arche.Lessons.Constructions.DoubleCube
