import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Rolled

open Real Metric Set
open scoped RealInnerProductSpace
open Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen

def i : Index := (0,false,false)
def j : Index := (0,true,false)
def centre (k : Index) := (2 : ℝ) • vec 2 k

lemma degrees : 52.5 * π / 180 < arccos (3/5) ∧ arccos (3/5) < 53.5 * π / 180 := by
  have lo : 3/5 < cos (52.5 * π / 180) := by
    rw [show 52.5 * π / 180 = π/2 - 37.5*π/180 by ring,cos_pi_div_two_sub]
    have h : (37.5 * π / 180)^3 ≤ (0.655:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d6]) _
    linarith [sin_gt_sub_cube (show 0 < 37.5 * π / 180 by positivity), pi_gt_d6]
  have hi : cos (53.5 * π / 180) < 3/5 := by
    rw [show 53.5 * π / 180 = π/2 - 36.5*π/180 by ring,cos_pi_div_two_sub]
    have h : (36.5 * π / 180)^5 ≤ (0.638:ℝ)^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d6]) _
    have hl : (0.637:ℝ)^3 ≤ (36.5 * π / 180)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _
    linarith [sin_lt_sub_cube_add_pow_five (show 0 < 36.5 * π / 180 by positivity),pi_lt_d6]
  have a := arccos_lt_arccos (by norm_num) lo (cos_le_one _)
  have b := arccos_lt_arccos (neg_one_le_cos _) hi (by norm_num)
  rw [arccos_cos (by positivity) (by linarith [pi_pos])] at a b
  exact ⟨a,b⟩

theorem certificate :
    Fintype.card Index = 12 ∧ (∀ k, dist (centre k) 0 = 2) ∧
    i ≠ j ∧ raw 2 i = !₂[0,1,2] ∧ raw 2 j = !₂[0,-1,2] ∧
    ‖raw 2 i‖ = √5 ∧ ‖raw 2 j‖ = √5 ∧ ⟪raw 2 i,raw 2 j⟫ = 3 ∧
    ⟪vec 2 i,vec 2 j⟫ = 3/5 ∧ (1:ℝ)/2 < 3/5 ∧
    52.5 * π / 180 < arccos (3/5) ∧ arccos (3/5) < 53.5 * π / 180 ∧
    dist (centre i) (centre j) < 2 ∧
    (ball (centre i) 1 ∩ ball (centre j) 1).Nonempty := by
  have hp : ⟪vec 2 i,vec 2 j⟫ = 3/5 := by rw [dot]; norm_num [i,j,ClaimsDevGeoPackingTouchingAThirteenthBall1.Dozen.code,value,B]
  have norm (k : Index) : ‖raw 2 k‖ = √5 := by
    have e := unit 2 k
    rw [vec,norm_smul,Real.norm_of_nonneg (by positivity)] at e
    norm_num at e
    field_simp at e
    exact e
  have h : dist (centre i) (centre j) < 2 := by
    rw [centre,centre,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
    have d := norm_sub_sq_real (vec 2 i) (vec 2 j)
    rw [unit,unit,hp] at d
    nlinarith
  refine ⟨by decide,fun k => by norm_num [centre,norm_smul,unit],by decide,?_,?_,
    norm i,norm j,?_,hp,by norm_num,degrees.1,degrees.2,h,?_⟩
  · norm_num [i,raw,signBit]
  · norm_num [j,raw,signBit]
  · norm_num [i,j,raw,signBit,PiLp.inner_apply,Fin.sum_univ_succ]
  · rw [← not_disjoint_iff_nonempty_inter, disjoint_ball_ball_iff one_pos one_pos]
    linarith

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Rolled

