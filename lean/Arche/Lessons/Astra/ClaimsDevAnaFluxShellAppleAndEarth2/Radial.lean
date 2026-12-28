import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Radial
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- Magnitude from the shell law, zero at the centre. -/
def pull (G : ℝ) (M : ℝ → ℝ) (r : ℝ) := G * M r / r^2

theorem distances {G R : ℝ} {M : ℝ → ℝ} (hr : 0 < R)
    (out : ∀ r ≥ R, M r = M R) (surf : pull G M R = 36) :
    pull G M (2*R) = 9 ∧ pull G M (3*R) = 4 ∧ pull G M (R+5*R) = 1 := by
  unfold pull at *
  rw [out _ (by linarith : R ≤ 2*R), out _ (by linarith : R ≤ 3*R),
    out _ (by linarith : R ≤ R+5*R)]
  rw [div_eq_iff (by positivity)] at surf
  rw [surf]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def mass (ρ : ℝ → ℝ) (r : ℝ) := ∫ s in (0:ℝ)..r, 4*π*s^2*ρ s

theorem even {G R d : ℝ} (_hr : 0 < R) (surf : pull G (mass (fun _ => d)) R = 12) :
    pull G (mass (fun _ => d)) (R/2) = 6 ∧ pull G (mass (fun _ => d)) (R/3) = 4 ∧
    pull G (mass (fun _ => d)) 0 = 0 := by
  have linear (r : ℝ) : pull G (mass (fun _ => d)) r = G * (4*π/3) * d * r := by
    unfold pull mass
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
    by_cases h : r = 0
    · simp [h]
    · norm_num
      field_simp
  rw [linear] at surf
  rw [linear,linear,linear]
  exact ⟨by linarith,by linarith,by ring⟩

theorem down {G r : ℝ} {ρ : ℝ → ℝ} (hg : 0 < G) (hr : 0 < r) (hc : Continuous ρ)
    (mean : mass ρ r = 4*π/3*r^3*6) :
    ((ρ r = 2.5 ∨ ρ r = 3.5) → ∀ᶠ s in 𝓝[<] r, pull G (mass ρ) r < pull G (mass ρ) s) ∧
    ((ρ r = 5 ∨ ρ r = 6) → ∀ᶠ s in 𝓝[<] r, pull G (mass ρ) s < pull G (mass ρ) r) := by
  have c : Continuous (fun s => 4*π*s^2*ρ s) := by fun_prop
  have dm : HasDerivAt (mass ρ) (4*π*r^2*ρ r) r :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) c.aestronglyMeasurable.stronglyMeasurableAtFilter
      c.continuousAt
  have dp : HasDerivAt (pull G (mass ρ)) (4*π*G*(ρ r - 4)) r := by
    apply ((dm.const_mul G).div ((hasDerivAt_id' r).pow 2) (by simp only [Pi.pow_apply]; positivity)).congr_deriv
    rw [mean]
    simp only [Pi.pow_apply]
    field_simp
    ring
  have sl := (hasDerivAt_iff_tendsto_slope.mp dp).mono_left
    (nhdsWithin_mono r (show Iio r ⊆ {r}ᶜ from fun _ h => ne_of_lt h))
  have pp : 0 < 4*π*G := by positivity
  constructor
  · intro h
    have neg : 4*π*G*(ρ r-4) < 0 := mul_neg_of_pos_of_neg pp (by rcases h with h|h <;> linarith)
    filter_upwards [sl.eventually (gt_mem_nhds neg), self_mem_nhdsWithin] with s hs lt
    rw [slope_def_field] at hs
    exact sub_pos.mp ((div_neg_iff.mp hs).resolve_right (by grind)).1
  · intro h
    have pos : 0 < 4*π*G*(ρ r-4) := mul_pos pp (by rcases h with h|h <;> linarith)
    filter_upwards [sl.eventually (lt_mem_nhds pos), self_mem_nhdsWithin] with s hs lt
    rw [slope_def_field] at hs
    exact sub_neg.mp ((div_pos_iff.mp hs).resolve_left (by grind)).1

/-- The point value at a jump cannot determine the change just below it. -/
theorem jump (G : ℝ) (hg : 0 < G) :
    ∃ ρ : ℝ → ℝ, ρ 1 = 2.5 ∧ mass ρ 1 = 4*π/3*1^3*6 ∧
      ∀ s ∈ Ioo 0 1, pull G (mass ρ) s < pull G (mass ρ) 1 := by
  let ρ : ℝ → ℝ := fun s => if s < 1 then 6 else if s ≤ 2 then 2.5 else 0
  have m (r : ℝ) (hr : 0 < r) (le : r ≤ 1) : mass ρ r = 4*π/3*r^3*6 := by
    calc
      _ = ∫ s in (0:ℝ)..r, 4*π*s^2*6 := by
        apply intervalIntegral.integral_congr_Ioo_of_le hr.le
        intro s hs
        simp [ρ,hs.2.trans_le le]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        <;> ring
  refine ⟨ρ, by simp [ρ], m 1 one_pos le_rfl, ?_⟩
  intro s hs
  have p := hs.1
  unfold pull
  rw [m s p hs.2.le, m 1 one_pos le_rfl]
  field_simp
  linarith [hs.2]

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Radial
