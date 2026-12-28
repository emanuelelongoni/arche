import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Near
noncomputable section

open Real
open scoped RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 3)
def north : V := !₂[0,0,1]
def triple : Fin 3 → V :=
  let a := sin (π/5)
  let c := cos (π/5)
  ![!₂[a,0,c],!₂[-a/2,√3*a/2,c],!₂[-a/2,-√3*a/2,c]]
def four : Fin 4 → V :=
  let u := √2/2
  ![!₂[u,0,u],!₂[0,u,u],!₂[-u,0,u],!₂[0,-u,u]]

lemma dots3 (i j : Fin 3) : ⟪triple i,triple j⟫ =
    if i = j then 1 else (3*cos (π/5)^2-1)/2 := by
  have e := sin_sq_add_cos_sq (π/5)
  have f := congrArg (fun x : ℝ => x * sin (π/5)^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  fin_cases i <;> fin_cases j <;> norm_num [triple,PiLp.inner_apply,Fin.sum_univ_three] <;>
    nlinarith only [e,f]

lemma dots4 (i j : Fin 4) : ⟪four i,four j⟫ =
    if i = j then 1 else if (i.val+j.val)%2 = 0 then 0 else 1/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [four,PiLp.inner_apply,Fin.sum_univ_three] <;>
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma latitude : cos (π/4) < cos (π/5) ∧ (3*cos (π/5)^2-1)/2 < 1/2 := by
  refine ⟨cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (by linarith [pi_pos]), ?_⟩
  rw [cos_pi_div_five]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5), sq_nonneg (√5 - 7/3)]

lemma rotate (p : V) (hp : ‖p‖ = 1) : ∃ U : V ≃ₗᵢ[ℝ] V, U north = p := by
  have hn : ‖north‖ = 1 := by norm_num [north,EuclideanSpace.norm_eq,Fin.sum_univ_three]
  exact ⟨_,Submodule.reflection_sub (hn.trans hp.symm)⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Near
