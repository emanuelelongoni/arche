import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Caps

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

lemma coord (x y : V) : ⟪x,y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul_comm,add_assoc]

lemma dots3 (i j : Fin 3) : ⟪triple i,triple j⟫ =
    if i = j then 1 else (3*cos (π/5)^2-1)/2 := by
  have e := sin_sq_add_cos_sq (π/5)
  rw [cos_pi_div_five] at e
  have f := congrArg (fun x : ℝ => x * sin (π/5)^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  rw [coord]
  fin_cases i <;> fin_cases j <;> norm_num [triple,PiLp.inner_apply,Fin.sum_univ_three] <;>
    nlinarith only [e,f]

lemma dots4 (i j : Fin 4) : ⟪four i,four j⟫ =
    if i = j then 1 else if (i.val+j.val)%2 = 0 then 0 else 1/2 := by
  rw [coord]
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
open Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared (Code)

def possible (p : V) (r : ℝ → Prop) := {n : ℕ | ∃ x : Fin n → V, Code x ∧ ∀ i, r ⟪p,x i⟫}

theorem certificate (p : V) (hp : ‖p‖ = 1) :
    IsGreatest (possible p (cos (π/6) < ·)) 1 ∧
    IsGreatest (possible p (cos (π/4) < ·)) 3 ∧
    IsGreatest (possible p (cos (π/4) ≤ ·)) 4 := by
  obtain ⟨U,hu⟩ := rotate p hp
  have un (v : V) (h : ⟪v,v⟫ = 1) : ‖U v‖ = 1 := by
    rw [U.norm_map]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  refine ⟨⟨⟨fun _ => p, ⟨fun _ => hp, fun i j ne => (ne (Subsingleton.elim _ _)).elim⟩,?_⟩,?_⟩,
    ⟨⟨fun i => U (triple i),⟨fun i => un _ (by rw [dots3,ite_eq_left rfl]),?_⟩,?_⟩,?_⟩,
    ⟨⟨fun i => U (four i),⟨fun i => un _ (by rw [dots4,ite_eq_left rfl]),?_⟩,?_⟩,?_⟩⟩
  · intro i
    rw [real_inner_self_eq_norm_sq,hp,cos_pi_div_six]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · rintro n ⟨x,hx,h⟩
    exact (Caps.how_many_near p hp x hx).1 h
  · intro i j ne
    rw [U.inner_map_map,dots3,ite_eq_right ne]
    exact latitude.2.le
  · intro i
    rw [← hu,U.inner_map_map,coord]
    fin_cases i <;> simpa [north,triple] using latitude.1
  · rintro n ⟨x,hx,h⟩
    exact (Caps.how_many_near p hp x hx).2.1 h
  · intro i j ne
    rw [U.inner_map_map,dots4,ite_eq_right ne]
    split <;> norm_num
  · intro i
    rw [← hu,U.inner_map_map,coord]
    fin_cases i <;> simp [north,four]
  · rintro n ⟨x,hx,h⟩
    exact (Caps.how_many_near p hp x hx).2.2 h

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Near
