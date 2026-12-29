import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Powers
noncomputable def I (b c : ℂ → ℂ) (r : ℂ) := r*(r-1) + b 0*r + c 0

theorem certificate :
    (∀ x u v w : ℂ, x/2 * (2*x*w + v + u) = x^2*w + x*(1/2)*v + (x/2)*u) ∧
    (∀ r, I (fun _ => 0) (fun x => x^2-2) r = 0 ↔ r = 2 ∨ r = -1) ∧
    (∀ r, I (fun _ => 1/2) (fun x => x/2) r = 0 ↔ r = 1/2 ∨ r = 0) ∧
    (-1:ℝ) < 2 ∧ (0:ℝ) < 1/2 := by
  refine ⟨by intros;ring,fun r => ?_,fun r => ?_,by norm_num⟩
  · rw [show I (fun _ => 0) (fun x => x^2-2) r = (r-2)*(r- -1) by unfold I;ring]
    simp only [mul_eq_zero,sub_eq_zero]
  · rw [show I (fun _ => 1/2) (fun x => x/2) r = (r-1/2)*r by unfold I;ring]
    simp only [mul_eq_zero,sub_eq_zero]
end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Powers
