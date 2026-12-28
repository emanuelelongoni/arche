import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Plane
open Filter Topology

theorem read_the_plane (x v : ℝ → ℝ) (t : ℝ)
    (dx : HasDerivAt x (v t) t) (dv : HasDerivAt v (-x t) t)
    (hx : x t = 1) (hv : v t = -1) :
    HasDerivAt x (-1) t ∧ HasDerivAt v (-1) t ∧
    HasDerivAt (fun u => |v u|) 1 t ∧ deriv x t < 0 ∧
    0 < deriv (fun u => |v u|) t := by
  rw [hv] at dx
  rw [hx] at dv
  have e : (fun u => |v u|) =ᶠ[𝓝 t] -v := by
    filter_upwards [dv.continuousAt.eventually (gt_mem_nhds (show v t < 0 by linarith))] with u hu
    exact abs_of_neg hu
  have speed : HasDerivAt (fun u => |v u|) 1 t := by
    simpa using dv.neg.congr_of_eventuallyEq e
  exact ⟨dx, dv, speed, by rw [dx.deriv]; norm_num, by rw [speed.deriv]; norm_num⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Plane
