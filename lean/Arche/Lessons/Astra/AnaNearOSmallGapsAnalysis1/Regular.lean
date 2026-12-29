import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Six

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Regular
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Angles

variable {a b u v : ℂ}

def changeBasis (a b u v : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (first a b).smulRight u + (second a b).smulRight v

lemma on_pair (d : det a b ≠ 0) (u v : ℂ) :
    changeBasis a b u v a = u ∧ changeBasis a b u v b = v := by
  obtain ⟨aa,ab,ba,bb⟩ := values d
  simp [changeBasis,aa,ab,ba,bb]

lemma inverse (h : det a b ≠ 0) (d : det u v ≠ 0) :
    (changeBasis u v a b).comp (changeBasis a b u v) = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x,y⟩ := on_pair d a b
  change changeBasis u v a b (first a b z • u + second a b z • v) = z
  rw [map_add,map_smul,map_smul,x,y,basis h]

def regularCorners : Set ℂ :=
  {dir 0,dir (π/3),dir (2*π/3),dir π,dir (4*π/3),dir (5*π/3)}

lemma third : dir (2*π/3) = dir (π/3) - dir 0 := by
  rw [show 2*π/3 = π - π/3 by ring,dir_zero]
  apply Complex.ext <;>
    simp only [dir_eq,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_pi_sub,
      Real.sin_pi_sub,Real.cos_pi_div_three] <;> ring

/-- Step 7, with the six equally spaced directions mapped in order. -/
theorem affine_hexagon (d : det u v ≠ 0) :
    ∃ E : ℂ ≃ₗ[ℝ] ℂ, E '' regularCorners = {u,v,v-u,-u,-v,-(v-u)} ∧
      E '' convexHull ℝ regularCorners = Six.hex u v := by
  have pos : 0 < det (dir 0) (dir (π/3)) := by
    rw [dir_det,sub_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let E : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofLinearMap (changeBasis (dir 0) (dir (π/3)) u v)
    (changeBasis u v (dir 0) (dir (π/3))) (inverse d pos.ne') (inverse pos.ne' d)
  have x : E (dir 0) = u := (on_pair pos.ne' u v).1
  have y : E (dir (π/3)) = v := (on_pair pos.ne' u v).2
  have z : E (dir (2*π/3)) = v-u := by rw [third,map_sub,x,y]
  have pi : dir π = -dir 0 := by simpa only [zero_add] using dir_pi 0
  have eq : E '' regularCorners = {u,v,v-u,-u,-v,-(v-u)} := by
    unfold regularCorners
    rw [show 4*π/3 = π/3+π by ring,show 5*π/3 = 2*π/3+π by ring,
      dir_pi,dir_pi,pi]
    simp only [image_insert_eq,image_singleton,map_neg,x,y,z]
  refine ⟨E,eq,?_⟩
  exact (E.toLinearMap.image_convexHull regularCorners).trans (congrArg (convexHull ℝ) eq)

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Regular
