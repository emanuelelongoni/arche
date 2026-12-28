import Arche.Lessons.Elliptic.Pendulum
open Real Filter Arche.Lessons.Elliptic Arche.Lessons.Elliptic.Agm
open scoped Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.PendulumPeriod

theorem certificate (g l : ℝ) (hg : 0 < g) (hl : 0 < l) :
    let V := fun t => -(g/l)*cos t
    (∀ t, HasDerivAt V ((g/l)*sin t) t) ∧ deriv V 0 = 0 ∧
    HasDerivAt (deriv V) (g/l) 0 ∧
    ∃ m : ℝ, 0 < m ∧ Tendsto (fun n => (means 1 (cos (π/4)) n).1) atTop (𝓝 m) ∧
      Tendsto (fun n => (means 1 (cos (π/4)) n).2) atTop (𝓝 m) ∧
      1.18 < 1/m ∧ 1/m < 1.181 ∧
      ∀ p v : ℝ → ℝ, (∀ t, HasDerivAt p (v t) t) →
        (∀ t, HasDerivAt v (-(g/l)*sin (p t)) t) → p 0 = π/2 → v 0 = 0 →
        IsLeast {T : ℝ | 0 < T ∧ Function.Periodic p T} (2*π*√(l/g)/m) := by
  intro V
  have d (t) : HasDerivAt V ((g/l)*sin t) t := by
    simpa [V] using (hasDerivAt_cos t).const_mul (-(g/l))
  refine ⟨d, by simp [(d 0).deriv], ?_, ?_⟩
  · rw [show deriv V = fun t => g/l*sin t from funext (fun t => (d t).deriv)]
    simpa using (hasDerivAt_sin 0).const_mul (g/l)
  have angle : π/2/2 = π/4 := by ring
  obtain ⟨m,hm,a,b,_,_⟩ := gauss zero_lt_one (show 0 < cos (π/4) by
    rw [cos_pi_div_four]; positivity)
  obtain ⟨r,c,lo,hi,_,_⟩ := Pendulum.numerical
  rw [angle] at c
  obtain rfl := tendsto_nhds_unique c a
  refine ⟨r,hm,a,b,(lt_div_iff₀ hm).mpr (by linarith),
    (div_lt_iff₀ hm).mpr (by linarith),?_⟩
  intro p v dp dv initial rest
  obtain ⟨s,_,h,_,_,least⟩ := Pendulum.period (a := π/2) (w := √(g/l))
    (by positivity) (by linarith [pi_pos]) (by positivity) dp
    (by simpa [sq_sqrt (div_pos hg hl).le] using dv) initial rest
  rw [angle] at h
  have eq := tendsto_nhds_unique h a
  rw [eq] at least
  rw [show √(l/g) = (√(g/l))⁻¹ by rw [← sqrt_inv, inv_div],
    show 2*π*(√(g/l))⁻¹/r = 2*π/(√(g/l)*r) by ring]
  exact least

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel1.PendulumPeriod
