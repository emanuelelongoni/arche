import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Residues

open Filter Topology Metric Complex Real circleIntegral
noncomputable section

def normalized (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ :=
  (∮ z in C(c,r), f z) / (2 * π * I)

/-- The residue is the normalized positive circle integral at every sufficiently
small positive radius. -/
def HasResidue (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), normalized f a r = b

lemma normalized_pole (f : ℂ → ℂ) (a : ℂ) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall a r)) :
    normalized (fun z => f z / (z-a)^(n+1)) a r =
      iteratedDeriv n f a / n.factorial := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [smul_eq_mul, one_div, inv_mul_eq_div] at h
  rw [normalized, h]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [Complex.I_ne_zero]

theorem three_residues :
    HasResidue (fun z => Complex.sin z / z^4) 0 (-1/6) ∧
    HasResidue (fun z => 1 / (z^2-1)) (-1) (-1/2) ∧
    HasResidue (fun z => Complex.cos z / z^2) 0 0 := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h := normalized_pole Complex.sin 0 3 (show 0 < r from hr) (by fun_prop)
    have dc : deriv Complex.cos = -Complex.sin := funext fun _ => Complex.deriv_cos
    norm_num [iteratedDeriv_succ',Complex.deriv_sin,dc,deriv_neg, Nat.factorial] at h
    simpa only [neg_div] using h
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with r hr hu
    have d : DifferentiableOn ℂ (fun z => (z-1)⁻¹) (closedBall (-1:ℂ) r) := by
      intro z hz
      have hn : z-1 ≠ 0 := by
        intro he
        rw [sub_eq_zero.mp he, mem_closedBall, dist_eq_norm] at hz
        norm_num [← one_add_one_eq_two] at hz
        linarith [show r < 1 from hu]
      exact ((differentiableAt_id.sub_const (1:ℂ)).inv hn).differentiableWithinAt
    have h := normalized_pole _ _ 0 (show 0 < r from hr) d
    have e : (fun z : ℂ => 1 / (z^2-1)) = fun z => (z-1)⁻¹ / (z - -1)^(0+1) := by
      funext z
      rw [show z^2-1 = (z-1)*(z - -1) by ring]
      simp [div_eq_mul_inv,mul_comm]
    rw [e,h]
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h := normalized_pole Complex.cos 0 1 (show 0 < r from hr) (by fun_prop)
    simpa [Complex.deriv_cos] using h

lemma kernel (a c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h : dist a c ≠ r) :
    (∮ z in C(c,r), (z-a)⁻¹) = (2 * π * I) * (if dist a c < r then 1 else 0) := by
  split
  · rw [integral_sub_inv_of_mem_ball (mem_ball.mpr (by assumption : dist a c < r)), mul_one]
  · have he : ∀ z ∈ closedBall c r, DifferentiableAt ℂ (fun w => (w-a)⁻¹) z := by
      intro z hz
      exact (differentiableAt_id.sub_const a).inv (sub_ne_zero.mpr (by
        rintro rfl
        exact (lt_of_le_of_ne (mem_closedBall.mp hz) h).not_ge (not_lt.mp (by assumption))))
    rw [mul_zero]
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
      (fun z hz => (he z hz).continuousAt.continuousWithinAt)
      (fun z hz => he z (ball_subset_closedBall hz.1))

def rational (z : ℂ) := (3*z-4)/(z*(z-2))

lemma split_rule (c : ℂ) (r : ℝ) (hr : 0 ≤ r) (h0 : dist 0 c ≠ r) (h2 : dist 2 c ≠ r) :
    normalized rational c r =
      2 * (if dist 0 c < r then 1 else 0) + (if dist 2 c < r then 1 else 0) := by
  have avoid (z : ℂ) (hz : z ∈ sphere c r) : z ≠ 0 ∧ z-2 ≠ 0 := by
    exact ⟨by rintro rfl; exact h0 (mem_sphere.mp hz),
      sub_ne_zero.mpr (by rintro rfl; exact h2 (mem_sphere.mp hz))⟩
  have d0 : CircleIntegrable (fun z => (2:ℂ) * (z-0)⁻¹) c r := by
    apply ContinuousOn.circleIntegrable hr
    intro z hz
    have hz0 := (avoid z hz).1
    simp only [sub_zero]
    exact (continuousAt_const.mul (continuousAt_id.inv₀ hz0)).continuousWithinAt
  have d2 : CircleIntegrable (fun z => (z-2)⁻¹) c r := by
    apply ContinuousOn.circleIntegrable hr
    intro z hz
    exact ((continuousAt_id.sub continuousAt_const).inv₀ (avoid z hz).2).continuousWithinAt
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [normalized, integral_congr (g := fun z => 2*(z-0)⁻¹ + (z-2)⁻¹) hr (by
    intro z hz
    obtain ⟨a,b⟩ := avoid z hz
    simp only [rational,sub_zero]
    field_simp
    ring), integral_add d0 d2, integral_const_mul, kernel 0 c r hr h0, kernel 2 c r hr h2]
  field_simp [Complex.I_ne_zero]

theorem two_circles :
    normalized rational 0 1 = 2 ∧ normalized rational 2 1 = 1 ∧
    normalized rational 0 5 = 3 := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [split_rule _ _ (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexRemovableMendedByASquare2.Residues
