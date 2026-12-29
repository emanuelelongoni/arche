import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rays
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Equation

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Collar
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims Borders Round Equation Rays

/-- Move a fraction t of the way along a ring, to its chosen end v. -/
def slide (i : Rim n) (v t : unitInterval) (q : Plane) :=
  point i (((1-t.val) + t.val * (rimRad i + v.val*(coreRad i - rimRad i)) / rho i q)
    • coords i q)
def mix (u v t : unitInterval) := (1-t.val)*u.val+t.val*v.val

lemma mix_mem (u v t : unitInterval) : mix u v t ∈ Icc (0:ℝ) 1 := by
  have a := sub_nonneg.mpr t.property.2
  have b := t.property.1
  constructor
  · exact add_nonneg (mul_nonneg a u.property.1) (mul_nonneg b v.property.1)
  · unfold mix
    linarith [mul_le_mul_of_nonneg_left u.property.2 a,mul_le_mul_of_nonneg_left v.property.2 b]

variable (i : Rim n) (v t : unitInterval) {q : Plane}

lemma slide_ray (d : D) (u : unitInterval) :
    slide i v t (ray false i d u) = ray false i d (mix u v t) := by
  have nz := (rad_pos false i d u.property).ne'
  rw [slide,radial _ _ _ u.property,ray,coords_point,smul_smul,ray]
  congr 2
  unfold mix
  field_simp
  simp only [rad,radius,Bool.false_eq_true,ite_false]
  ring

lemma slide_init (q : Plane) : slide i v 0 q = q := by simp [slide]

lemma rho_pos (p : q ∈ P n) (h : coreGap i q ≤ 0) : 0 < rho i q := by
  obtain ⟨d,u,rfl⟩ := write_ring false i q p h
  rw [radial _ _ _ u.property]
  exact rad_pos _ _ _ u.property

lemma slide_at (p : q ∈ P n) (h : coreGap i q ≤ 0) :
    ContinuousAt (fun z : unitInterval × Plane => slide i v z.1 z.2) (t,q) := by
  unfold slide
  have nz := (rho_pos i p h).ne'
  fun_prop (disch := exact nz)

lemma slide_mem (p : q ∈ P n) (h : coreGap i q ≤ 0) :
    slide i v t q ∈ P n := by
  obtain ⟨d,u,rfl⟩ := write_ring false i q p h
  rw [slide_ray]
  exact ray_mem false i d (mix_mem u v t)

lemma on_rim (p : q ∈ P n) (h : coreGap i q ≤ 0) :
    slide i 0 1 q ∈ frontier (P n) := by
  obtain ⟨d,u,rfl⟩ := write_ring false i q p h
  rw [slide_ray,ray_front i d (mix_mem _ _ _)]
  simp [mix]

lemma keep_rim (p : q ∈ P n) (h : coreGap i q ≤ 0)
    (b : q ∈ frontier (P n)) : slide i 0 t q = q := by
  obtain ⟨d,u,rfl⟩ := write_ring false i q p h
  have e := (ray_front i d u.property).mp b
  rw [slide_ray]
  simp [mix,e]

lemma to_core (p : q ∈ P n) (h : coreGap i q ≤ 0) : slide i 1 1 q ∈ core n := by
  obtain ⟨d,u,rfl⟩ := write_ring false i q p h
  rw [slide_ray,ray_core _ _ _ (mix_mem _ _ _)]
  simp [mix]

lemma keep_core (h : coreGap i q = 0) : slide i 1 t q = q := by
  have e := (gap_zero i).mp h
  have ne := (radii i).2.1.ne'
  rw [slide,e]
  simp [ne]

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Collar
