import Mathlib

namespace Arche.Lessons.Surfaces.Polyhedra
open Real EuclideanGeometry
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Each corner slot also labels the opposite side.
structure Mesh (V E F : Type) where
  point : F → Fin 3 → Plane
  distinct : ∀ f, point f 1 ≠ point f 0
  vertex : F × Fin 3 → V
  sides : (F × Fin 3) ≃ (E × Bool)

variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F] (m : Mesh V E F)

def angleAt (x : F × Fin 3) : ℝ :=
  let p := m.point x.1
  ![angle (p 2) (p 0) (p 1), angle (p 0) (p 1) (p 2), angle (p 1) (p 2) (p 0)] x.2

def incident (v : V) : ℝ := by
  classical
  exact ∑ x, if m.vertex x = v then angleAt m x else 0

def defect (v : V) := 2 * π - incident m v

omit [Fintype V] [Fintype E] [Fintype F] in
lemma triangle (f : F) : ∑ i, angleAt m (f,i) = π := by
  simp [Fin.sum_univ_succ, angleAt]
  linear_combination angle_add_angle_add_angle_eq_pi (m.point f 2) (m.distinct f)

omit [Fintype E] in
lemma total : ∑ v, incident m v = π * Fintype.card F := by
  classical
  unfold incident
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  simp [triangle, mul_comm]

omit [Fintype V] in
include m in
lemma sideCount : 3 * (Fintype.card F : ℝ) = 2 * Fintype.card E := by
  have h := Fintype.card_congr m.sides
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  rw [mul_comm, mul_comm 2]
  exact_mod_cast h

/-- geo.surfaces.polyhedra.proof, the general defect identity. -/
theorem sumDefect : ∑ v, defect m v =
    2 * π * ((Fintype.card V : ℝ) - Fintype.card E + Fintype.card F) := by
  have angles := total m
  have missing : ∑ v, defect m v = 2 * π * Fintype.card V - π * Fintype.card F := by
    simp [defect, Finset.sum_sub_distrib, angles, mul_comm]
  have sides := sideCount m
  rw [missing]
  linear_combination -π * sides

end
end Arche.Lessons.Surfaces.Polyhedra
