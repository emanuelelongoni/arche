import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Mine
set_option autoImplicit false

open Set intervalIntegral

def mass (ρ : ℝ → ℝ) (r : ℝ) := ∫ s in 0..r, 4*π*s^2*ρ s

def gravity (G : ℝ) (ρ : ℝ → ℝ) (r : ℝ) := G * mass ρ r / r^2

def meanDensity (ρ : ℝ → ℝ) (r : ℝ) := mass ρ r / (4*π*r^3/3)

theorem slope {R r : ℝ} (G : ℝ) (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 R))
    (hr : 0 < r) (hrR : r ≤ R) :
    HasDerivWithinAt (gravity G ρ) (4*π*G*(ρ r - 2/3 * meanDensity ρ r)) (Icc 0 R) r := by
  have hc : ContinuousOn (fun s => 4*π*s^2*ρ s) (Icc 0 R) := by fun_prop
  have : Fact (r ∈ Icc 0 R) := ⟨hr.le, hrR⟩
  have hm : HasDerivWithinAt (mass ρ) (4*π*r^2*ρ r) (Icc 0 R) r := by
    refine integral_hasDerivWithinAt_right ?_
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (hc r ⟨hr.le,hrR⟩)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact hc.mono (Icc_subset_Icc_right hrR)
  convert (hm.const_mul G).div ((hasDerivWithinAt_id r (Icc 0 R)).pow 2)
    (by simpa using pow_ne_zero 2 hr.ne') using 1
  all_goals try rfl
  simp only [meanDensity, Pi.pow_apply, id_eq]
  have := pi_pos
  field_simp
  ring

theorem uniform (G d r : ℝ) (hr : 0 < r) :
    gravity G (fun _ => d) r = (4*π/3)*G*d*r := by
  unfold gravity mass
  rw [integral_mul_const, integral_const_mul, integral_pow]
  norm_num
  field_simp

theorem certificate :
    (∀ (R r G : ℝ) (ρ : ℝ → ℝ), ContinuousOn ρ (Icc 0 R) → 0 < r → r ≤ R →
      HasDerivWithinAt (gravity G ρ) (4*π*G*(ρ r - 2/3 * meanDensity ρ r)) (Icc 0 R) r) ∧
    (∀ G d r : ℝ, 0 < r → gravity G (fun _ => d) r = (4*π/3)*G*d*r) :=
  ⟨fun _ _ => slope, uniform⟩

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth1.Mine
