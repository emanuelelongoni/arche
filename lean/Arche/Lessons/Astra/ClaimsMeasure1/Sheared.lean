import Arche.Lessons.Astra.ClaimsMeasure1.Dots
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsMeasure1.Sheared
open Set MeasureTheory Metric Real
noncomputable section

open Dots

def shear (k : ℝ) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin' !![1,k; 0,1]

def stretch (a b : ℝ) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin' !![a,0; 0,b]

def disc : Set Plane := WithLp.toLp 2 ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

def ellipse (a b : ℝ) : Set Plane := {x | (x 0 / a)^2 + (x 1 / b)^2 ≤ 1}

theorem factor (f : Plane ≃ₗ[ℝ] Plane) :
    ∃ k : ℝ, 0 < k ∧ ∀ A : Set Plane, Figure A →
      HasSize A (volume.real A) ∧ Figure (f '' A) ∧ HasSize (f '' A) (k * volume.real A) := by
  have hd : LinearMap.det (f : Plane →ₗ[ℝ] Plane) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det f).ne_zero
  refine ⟨_,abs_pos.mpr hd,fun A h => ?_⟩
  have res := linear h _ hd
  exact ⟨size h,res.1,res.2.2⟩

theorem shear_area (k : ℝ) :
    (∀ x, shear k x = ![x 0 + k*x 1,x 1]) ∧
    ∀ A : Set Plane, Figure A →
      Figure (shear k '' A) ∧ HasSize (shear k '' A) (volume.real A) := by
  constructor
  · intro x
    ext i
    fin_cases i <;> simp [shear,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · intro A h
    have d : LinearMap.det (shear k) = 1 := by simp [shear,Matrix.det_fin_two]
    have res := linear h (shear k) (by simp [d])
    exact ⟨res.1,by simpa only [d,abs_one,one_mul] using res.2.2⟩

theorem stretch_area (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ x, stretch a b x = ![a*x 0,b*x 1]) ∧
    ∀ A : Set Plane, Figure A →
      Figure (stretch a b '' A) ∧ HasSize (stretch a b '' A) (a*b * volume.real A) := by
  constructor
  · intro x
    ext i
    fin_cases i <;> simp [stretch,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · intro A h
    have d : LinearMap.det (stretch a b) = a*b := by simp [stretch,Matrix.det_fin_two]
    have res := linear h (stretch a b) (by rw [d]; positivity)
    exact ⟨res.1,by simpa only [d,abs_of_pos (mul_pos ha hb)] using res.2.2⟩

private lemma disc_area : Figure disc ∧ volume.real disc = π := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have co : IsCompact disc := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have cv : Convex ℝ disc := (convex_closedBall _ _).linear_preimage e.toLinearMap
  refine ⟨⟨co.isBounded,(thin_iff co.isBounded).mpr (cv.addHaar_frontier volume)⟩,?_⟩
  rw [disc,measureReal_def,(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (k := 1) (by simp)]
  simp [ENNReal.toReal_ofReal pi_nonneg]

private lemma disc_eq (x : Plane) : x ∈ disc ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  change (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 ↔ _
  rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,Real.norm_eq_abs]

theorem ellipse_area (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    stretch a b '' disc = ellipse a b ∧ Figure (ellipse a b) ∧ HasSize (ellipse a b) (π*a*b) := by
  obtain ⟨act,h⟩ := stretch_area a b ha hb
  have eq : stretch a b '' disc = ellipse a b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [act]
      simpa [ellipse,ha.ne',hb.ne'] using (disc_eq y).mp hy
    · intro hx
      refine ⟨![x 0/a,x 1/b],(disc_eq _).mpr hx,?_⟩
      rw [act]
      ext i
      fin_cases i <;> simp <;> field_simp
  have hd := h disc disc_area.1
  rw [eq,disc_area.2,show a*b*π = π*a*b by ring] at hd
  exact ⟨eq,hd⟩

theorem certificate :
    (type_of% factor) ∧ (type_of% shear_area) ∧ (type_of% stretch_area) ∧
    (type_of% disc_area) ∧ (type_of% ellipse_area) :=
  ⟨factor,shear_area,stretch_area,disc_area,ellipse_area⟩

end
end Arche.Lessons.Astra.ClaimsMeasure1.Sheared
