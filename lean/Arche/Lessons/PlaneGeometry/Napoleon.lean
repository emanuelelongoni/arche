import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Napoleon

open Complex
def t := exp (Real.pi / 3 * I)
def ω := exp (2 * Real.pi / 3 * I)

lemma turn : t^2 = ω ∧ t^3 = -1 := by
  unfold t ω
  constructor
  · rw [← exp_natCast_mul]; congr 1; push_cast; ring
  · rw [← exp_natCast_mul,← exp_pi_mul_I]; congr 1; push_cast; ring

lemma roots : ω^3 = 1 ∧ 1+ω+ω^2 = 0 ∧ t = -ω^2 := by
  have cube : ω^3 = 1 := by
    unfold ω
    rw [← exp_natCast_mul,← exp_two_pi_mul_I]; congr 1; push_cast; ring
  have ne : ω ≠ 1 := by
    intro h
    have im := congrArg Complex.im h
    unfold ω at im
    rw [exp_mul_I,← ofReal_ofNat,← ofReal_mul,← ofReal_ofNat,← ofReal_div] at im
    rw [← ofReal_cos,← ofReal_sin] at im
    simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,one_im] at im
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2*Real.pi/3)
      (by linarith [Real.pi_pos])).ne' im
  refine ⟨cube,?_,?_⟩
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination cube
  · rw [← turn.1]
    linear_combination t * turn.2

lemma criterion (u v w : ℂ) :
    u+ω*v+ω^2*w = 0 ↔ w-u = t*(v-u) := by
  rw [roots.2.2]
  constructor
  · intro h
    linear_combination ω*h - w*roots.1 - u*roots.2.1
  · intro h
    linear_combination ω^2*h - (v-u)*ω*roots.1 + u*roots.2.1

def center (u v : ℂ) := (u+v+(u+t*(v-u)))/3

/-- geo.plane.napoleon.proof-by-numbers -/
theorem numbers (a b c : ℂ) :
    center c b + ω*center a c + ω^2*center b a = 0 := by
  have formula (u v : ℂ) : center u v = ((1-ω^2)*v+(1-ω)*u)/3 := by
    have hp := (criterion u v (u+t*(v-u))).mpr (by ring)
    have third : u+t*(v-u) = -ω*u-ω^2*v := by
      linear_combination ω*hp - (u+t*(v-u))*roots.1
    unfold center
    rw [third]
    ring
  rw [formula,formula,formula]
  have A : ω*(1-ω)+ω^2*(1-ω^2) = 0 := by linear_combination -ω*roots.1
  have B : (1-ω^2)+ω^2*(1-ω) = 0 := by linear_combination -roots.1
  have C : (1-ω)+ω*(1-ω^2) = 0 := by linear_combination -roots.1
  linear_combination a/3*A + b/3*B + c/3*C

def rot (u z : ℂ) := u+ω*(z-u)

/-- geo.plane.napoleon.proof-by-rotations -/
theorem rotations (a b c : ℂ) :
    center c b + ω*center a c + ω^2*center b a = 0 := by
  let A := center c b
  let B := center a c
  let C := center b a
  have next (u v : ℂ) : rot (center u v) u = v := by
    unfold rot center
    rw [roots.2.2]
    linear_combination (v-u)/3*roots.1 + (u-v)/3*roots.2.1
  have fixed : rot B (rot C (rot A c)) = c := by
    unfold A B C
    rw [next,next,next]
  have identity (z : ℂ) : rot B (rot C (rot A z)) = z := by
    unfold rot at *
    linear_combination fixed + (z-c)*roots.1
  have compose (u v w z : ℂ) :
      rot w (rot v (rot u z)) = z+(1-ω)*(w+ω*v+ω^2*u) := by
    unfold rot
    linear_combination z*roots.1
  have h := identity 0
  rw [compose,zero_add] at h
  have nonzero : 1-ω ≠ 0 := by
    intro e
    have H := roots.2.1
    rw [← sub_eq_zero.mp e] at H
    norm_num at H
  have relation := (mul_eq_zero.mp h).resolve_left nonzero
  change A+ω*B+ω^2*C = 0
  linear_combination ω*relation - A*roots.1

end Arche.Lessons.PlaneGeometry.Napoleon
