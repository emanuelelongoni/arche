import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Heron

open Complex

/-- geo.plane.heron.proof, with the two edges based at the common vertex. -/
theorem heron (u v : ℂ) :
    let a := ‖u‖
    let b := ‖v‖
    let c := ‖u-v‖
    let F := |u.re*v.im-u.im*v.re| / 2
    let s := (a+b+c)/2
    F^2 = s*(s-a)*(s-b)*(s-c) := by
  intro a b c F s
  let D := u.re*v.im-u.im*v.re
  let L := u.re*v.re+u.im*v.im
  have sq (z : ℂ) : ‖z‖^2 = z.re*z.re+z.im*z.im :=
    (normSq_eq_norm_sq z).symm
  have gram : D^2+L^2 = a^2*b^2 := by
    unfold D L a b
    rw [sq,sq]
    ring
  have area : 2*F = |D| := by change 2*(|D|/2) = _; ring
  have dot : a^2+b^2-c^2 = 2*L := by
    unfold a b c L
    rw [sq,sq,sq,sub_re,sub_im]
    ring
  have key : 16*F^2 = 4*a^2*b^2-(a^2+b^2-c^2)^2 := by
    rw [dot,show 16*F^2 = 4*(2*F)^2 by ring,area,sq_abs]
    linear_combination 4*gram
  have factors : 16*F^2 = 16*(s*(s-a)*(s-b)*(s-c)) := calc
    _ = _ := key
    _ = (2*a*b+a^2+b^2-c^2)*(2*a*b-a^2-b^2+c^2) := by ring
    _ = ((a+b)^2-c^2)*(c^2-(a-b)^2) := by ring
    _ = (a+b+c)*(a+b-c)*(c+a-b)*(c-a+b) := by ring
    _ = _ := by unfold s; ring
  linarith

end Arche.Lessons.PlaneGeometry.Heron
