import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Ball

theorem ball_velocity (x v : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-10) t) (start : x 0 = 2) (finish : x 1 = 2) :
    v 0 = 5 ∧ v (1/2) = 0 ∧ IsGreatest (Set.range x) (13/4) ∧
    (∀ t, v t = 5 - 10*t ∧ x t = 2 + 5*t - 5*t^2) := by
  have fixed (f : ℝ → ℝ) (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) t 0
  have speed (t : ℝ) : v t = v 0 - 10*t := by
    have h := fixed (fun u => v u + 10*u)
      (fun u => ((dv u).add ((hasDerivAt_id' u).const_mul 10)).congr_deriv (by norm_num)) t
    linarith
  have pos (t : ℝ) : x t = 2 + v 0*t - 5*t^2 := by
    have h := fixed (fun u => x u - v 0*u + 5*u^2) (fun u => by
      have d := hasDerivAt_id' u
      refine (((dx u).sub (d.const_mul (v 0))).add ((d.pow 2).const_mul 5)).congr_deriv ?_
      rw [speed u]
      ring) t
    linarith
  have first : v 0 = 5 := by linarith [pos 1]
  refine ⟨first, by rw [speed, first]; norm_num, ⟨⟨1/2, ?_⟩, ?_⟩, ?_⟩
  · rw [pos, first]; norm_num
  · rintro _ ⟨t, rfl⟩
    rw [pos, first]
    nlinarith [sq_nonneg (t-1/2)]
  · intro t
    rw [speed, pos, first]
    exact ⟨rfl,rfl⟩

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoPicturesBallInTheAir2.Ball
