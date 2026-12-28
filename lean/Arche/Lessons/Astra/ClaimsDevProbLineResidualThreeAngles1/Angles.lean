import Mathlib

open MeasureTheory ProbabilityTheory
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Angles

abbrev Vec := Fin 3 → ℝ
def Y : Vec := ![1,-8,10]
def P : Vec := ![0,-9,9]

/-- Express projection by membership in the plane and orthogonality of the difference. -/
theorem angles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (x y z : Ω → ℝ) (s : ℝ)
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hz : MemLp z 2 μ)
    (mx : μ[x] = 0) (my : μ[y] = 0) (mz : μ[z] = 0)
    (vx : Var[x; μ] = s^2) (vy : Var[y; μ] = s^2) (vz : Var[z; μ] = s^2)
    (xy : cov[x,y; μ] = 0) (xz : cov[x,z; μ] = 0) (yz : cov[y,z; μ] = 0) :
    (∫ ω, (x ω + y ω + z ω)^2 / 3 ∂μ) = s^2 ∧
    (∑ i, P i) = 0 ∧ (∀ w : Vec, (∑ i, w i) = 0 → (∑ i, (Y-P) i * w i) = 0) ∧
    Y-P = ![1,1,1] ∧ (∑ i, ((Y-P) i)^2) = 3 := by
  have h : μ[x+y+z] = 0 := by
    rw [integral_add' ((hx.add hy).integrable (by norm_num)) (hz.integrable (by norm_num)),
      integral_add' (hx.integrable (by norm_num)) (hy.integrable (by norm_num)), mx, my, mz]
    norm_num
  have v := variance_add (hx.add hy) hz
  rw [variance_add hx hy, covariance_add_left hx hy hz, vx, vy, vz, xy, xz, yz,
    variance_eq_integral ((hx.add hy).add hz).aestronglyMeasurable.aemeasurable, h] at v
  simp only [Pi.add_apply, sub_zero] at v
  have hp : Y-P = ![1,1,1] := by
    ext i
    fin_cases i <;> norm_num [Y,P]
  refine ⟨?_, by norm_num [P,Fin.sum_univ_three], ?_, hp, ?_⟩
  · rw [integral_div, v]
    ring
  · intro w hw
    rw [hp]
    simpa [Fin.sum_univ_three] using hw
  · rw [hp]
    norm_num [Fin.sum_univ_three]

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Angles
