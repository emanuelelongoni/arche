import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Quarter
open MeasureTheory Set Real Filter Topology
noncomputable section

def u (x : ℝ) := 16*x*(1-x)
def chord (x : ℝ) :=
  if x ≤ 1/4 then 4*x*u (1/4) else (1-x)/(1-1/4)*u (1/4)

theorem certificate :
    u 0 = 0 ∧ u 1 = 0 ∧ (∀ x, -deriv (deriv u) x = 32) ∧
    chord (1/4) = 3 ∧ chord (1/2) = 2 ∧ u (1/2) = 4 := by
  have d : deriv u = fun x => 16*(1-x)-16*x := by
    funext x
    unfold u
    convert (((hasDerivAt_id' x).const_mul (16:ℝ)).mul ((hasDerivAt_id' x).const_sub 1)).deriv using 1 <;> ring
  rw [d]
  norm_num [chord,u]
  intro x
  rw [(((hasDerivAt_id' x).const_sub (1:ℝ) |>.const_mul 16).fun_sub ((hasDerivAt_id' x).const_mul 16)).deriv]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner2.Quarter
