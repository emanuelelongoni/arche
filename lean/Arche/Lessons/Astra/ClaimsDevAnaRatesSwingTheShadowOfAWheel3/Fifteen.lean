import Arche.Lessons.Elliptic.Pendulum
import Arche.Lessons.Astra.PhysForce1.Shared

open Real Filter Arche.Lessons.Elliptic Arche.Lessons.Elliptic.Agm

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Fifteen

def release (g l : ℝ) (p v : ℝ → ℝ) :=
  (∀ t, HasDerivAt p (v t) t) ∧ (∀ t, HasDerivAt v (-(g/l)*sin (p t)) t) ∧
  p 0 = π/12 ∧ v 0 = 0

/-- Two half-angle steps starting at 30 degrees. -/
private lemma enclosure : 0.991 < cos (π/12/2) ∧ cos (π/12/2) < 0.9919 := by
  have lo : 1.732 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hi : √3 ≤ 1.7321 := sqrt_le_iff.mpr (by norm_num)
  have pos := cos_pos_of_mem_Ioo (x := π/12) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e := cos_two_mul (π/12)
  rw [show 2*(π/12) = π/6 by ring, cos_pi_div_six] at e
  have a : 0.965 < cos (π/12) ∧ cos (π/12) < 0.966 := by
    constructor <;> nlinarith
  have pos' := cos_pos_of_mem_Ioo (x := π/12/2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have d := cos_two_mul (π/12/2)
  rw [two_mul, add_halves] at d
  constructor <;> nlinarith [a.1, a.2]

theorem certificate (g l : ℝ) (hg : 0 < g) (hl : 0 < l) :
    (∃ p v, release g l p v) ∧
    ∃ r : ℝ, 1.004 < r ∧ r < 1.005 ∧ ∀ p v, release g l p v →
      IsLeast {T : ℝ | 0 < T ∧ Function.Periodic p T} (r * (2 * π * √(l/g))) := by
  constructor
  · let V (t : ℝ) := -(g/l)*cos t
    have d (t) : HasDerivAt V ((g/l)*sin t) t := by
      simpa [V] using (hasDerivAt_cos t).const_mul (-(g/l))
    have bound : ∃ M, ∀ x, -M ≤ V x := by
      refine ⟨g/l, fun x => ?_⟩
      unfold V
      nlinarith [mul_le_mul_of_nonneg_left (cos_le_one x) (div_pos hg hl).le]
    obtain ⟨p,v,path,p0,v0⟩ := PhysForce1.Shared.global zero_lt_one
      (show ContDiff ℝ 2 V by unfold V; fun_prop) bound (π/12) 0
    refine ⟨p,v,path.dx,fun t => ?_,p0,v0⟩
    simpa [(d (p t)).deriv] using path.dv t
  obtain ⟨lo,hi⟩ := enclosure
  obtain ⟨m,hm,a,_,bounds⟩ := Agm.convergence zero_lt_one
    (show 0 < cos (π/12/2) by linarith)
  have b : √(1*cos (π/12/2)) ≤ m ∧ m ≤ (1+cos (π/12/2))/2 := bounds 0
  have low : 0.9951 < √(1*cos (π/12/2)) :=
    (lt_sqrt (by norm_num)).mpr (by linarith)
  refine ⟨1/m,(lt_div_iff₀ hm).mpr (by linarith [b.2]),
    (div_lt_iff₀ hm).mpr (by linarith [b.1]),?_⟩
  rintro p v ⟨dp,dv,p0,v0⟩
  obtain ⟨s,_,h,_,_,least⟩ := Pendulum.period (a := π/12) (w := √(g/l))
    (by positivity) (by linarith [pi_pos]) (by positivity) dp
    (by simpa [sq_sqrt (div_pos hg hl).le] using dv) p0 v0
  rw [tendsto_nhds_unique h a] at least
  rw [show √(l/g) = (√(g/l))⁻¹ by rw [← sqrt_inv, inv_div],
    show 1/m*(2*π*(√(g/l))⁻¹) = 2*π/(√(g/l)*m) by ring]
  exact least

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Fifteen
