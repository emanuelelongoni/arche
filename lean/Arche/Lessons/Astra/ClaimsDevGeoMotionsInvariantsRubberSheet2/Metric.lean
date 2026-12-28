import Arche.Drills.Items.ThreePoints

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Metric

open Arche.Drills.Items.ThreePoints Arche.Lessons.First.G1Affine.Group EuclideanGeometry
open scoped Affine

/-- An affine bijection breaks both the bisecting ray through the opposite midpoint
and the equal distances from the centre of an equilateral triangle. -/
def Fails : Prop :=
  ∃ (A B C M O : E) (g : Aff ℝ E),
    Tri A B C ∧ EqualSides A B C ∧ Tri (g.1 A) (g.1 B) (g.1 C) ∧
    M = midpoint ℝ A B ∧ g.1 M = midpoint ℝ (g.1 A) (g.1 B) ∧
    ∠ M C A = ∠ M C B ∧ ∠ (g.1 M) (g.1 C) (g.1 A) ≠ ∠ (g.1 M) (g.1 C) (g.1 B) ∧
    dist O A = dist O B ∧ dist O B = dist O C ∧ dist (g.1 O) (g.1 A) ≠ dist (g.1 O) (g.1 B)

theorem fails : Fails := by
  obtain ⟨ht, he⟩ := equal_sides_example
  have t : Tri !₂[(0 : ℝ), 0] !₂[(4 : ℝ), 0] !₂[(1 : ℝ), 1] := tri_iff_det.2 (by norm_num)
  obtain ⟨g, ⟨gA, gB, gC⟩, -⟩ := existsUnique_aff hasDim_E ht t
  have hM : (!₂[(1 : ℝ), 0] : E) = midpoint ℝ !₂[(0 : ℝ), 0] !₂[(2 : ℝ), 0] := by
    ext i; fin_cases i <;> norm_num [midpoint_eq_smul_add]
  have gmid : g.1 !₂[(1 : ℝ), 0] =
      midpoint ℝ (g.1 !₂[(0 : ℝ), 0]) (g.1 !₂[(2 : ℝ), 0]) := by
    obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
    rw [← hF, hM, F.map_midpoint]
  have gM : g.1 !₂[(1 : ℝ), 0] = !₂[(2 : ℝ), 0] := by
    rw [gmid, gA, gB]
    ext i; fin_cases i <;> norm_num [midpoint_eq_smul_add]
  have hH : (!₂[(1 : ℝ), √3 / 3] : E) =
      ((1 / 3 : ℝ) • (!₂[(2 : ℝ), 0] - !₂[(0 : ℝ), 0]) +
        (1 / 3 : ℝ) • (!₂[(1 : ℝ), √3] - !₂[(0 : ℝ), 0])) +ᵥ !₂[(0 : ℝ), 0] := by
    ext i; fin_cases i <;> simp <;> ring
  have gH : g.1 !₂[(1 : ℝ), √3 / 3] = !₂[(5 / 3 : ℝ), 1 / 3] := by
    obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
    rw [← hF] at gA gB gC ⊢
    have sub : ∀ P Q : E, F.linear (P - Q) = F P - F Q := F.linear_apply_vsub
    rw [hH, F.map_vadd, map_add, map_smul, map_smul, sub, sub, gA, gB, gC]
    ext i; fin_cases i <;> norm_num
  refine ⟨_, _, _, _, !₂[(1 : ℝ), √3 / 3], g, ht, he, by rwa [gA, gB, gC],
    hM, gmid, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, ← dist_eq_norm]
    rw [dist_comm !₂[(0 : ℝ), 0], ← he.2]
    simp [inner_E]
  · rw [gM, gA, gB, gC]
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    intro h
    have hzero := InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
      (!₂[(2 : ℝ), 0] - !₂[(1 : ℝ), 1] : E) (!₂[(0 : ℝ), 0] - !₂[(1 : ℝ), 1])
    rw [h, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hzero
    norm_num [inner_E] at hzero
  · simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    norm_num
  · simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    congr 1
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [gH, gA, gB]
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    exact ne_of_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Metric
