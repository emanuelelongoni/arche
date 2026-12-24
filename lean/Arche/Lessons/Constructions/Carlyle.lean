import Arche.Lessons.Constructions.Fold
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-! The circle of Carlyle solves a quadratic equation. -/

noncomputable section
namespace Arche.Lessons.Constructions.Carlyle

open Fold EuclideanGeometry
open scoped InnerProductSpace

/-- Step 1 (Thales). The points of the circle with the diameter from `u` to `v`. -/
lemma thales {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v z : V) :
    z ∈ Sphere.ofDiameter u v ↔ ⟪z - u, z - v⟫_ℝ = 0 := by
  let m := midpoint ℝ u v
  let w := (2⁻¹ : ℝ) • (u - v)
  have hu : z - u = (z - m) - w := by
    simp only [m, w, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hv : z - v = (z - m) + w := by
    simp only [m, w, midpoint_eq_smul_add, invOf_eq_inv]; module
  have key : ⟪z - u, z - v⟫_ℝ = ‖z - m‖^2 - ‖w‖^2 := by
    rw [hu, hv, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm w]
    ring
  have radius : dist u v / 2 = ‖w‖ := by
    rw [norm_smul, dist_eq_norm]; norm_num; ring
  rw [key, mem_sphere]
  change dist z m = dist u v / 2 ↔ _
  rw [radius, dist_eq_norm, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- The circle with the diameter from `(0,1)` to `(s,q)`. -/
def circle (s q : ℝ) : Sphere Plane := .ofDiameter !₂[0, 1] !₂[s, q]

/-- Step 2. -/
lemma mem_circle (s q x : ℝ) : !₂[x, 0] ∈ circle s q ↔ x^2 - s * x + q = 0 := by
  rw [circle, thales, inner_eq]
  simp
  constructor <;> intro h <;> linarith

/-- geo.constructions.carlyle.proof. The criterion, the centre, and the circle that is one point. -/
theorem carlyle :
    (∀ s q x : ℝ, !₂[x, 0] ∈ circle s q ↔ x^2 - s * x + q = 0) ∧
    (∀ s q : ℝ, (circle s q).center = !₂[s / 2, (1 + q) / 2]) ∧
    ((circle 0 1 : Set Plane) = {!₂[0, 1]} ∧ ¬ ∃ x : ℝ, x^2 - 0 * x + 1 = 0) := by
  refine ⟨mem_circle, fun s q => ?_, ?_, ?_⟩
  · change midpoint ℝ _ _ = _
    rw [midpoint_eq_smul_add]
    apply plane_ext <;> simp <;> ring
  · ext z
    change z ∈ Sphere.ofDiameter _ _ ↔ _
    rw [thales, inner_self_eq_zero, sub_eq_zero, Set.mem_singleton_iff]
  · rintro ⟨x, hx⟩
    nlinarith [sq_nonneg x]

end Arche.Lessons.Constructions.Carlyle
