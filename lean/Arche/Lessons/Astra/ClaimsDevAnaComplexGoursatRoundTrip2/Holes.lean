import Mathlib

open Complex Real Metric
open scoped ComplexConjugate

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Holes
noncomputable section

/-- Integrate dz/z along c + R exp(it), from angle zero to angle b. -/
def arc (c : ℂ) (R b : ℝ) : ℂ :=
  ∫ t : ℝ in 0..b, deriv (circleMap c R) t * (1 / circleMap c R t)

private lemma centered (R b : ℝ) (hr : R ≠ 0) : arc 0 R b = b * I := by
  have e (t : ℝ) : deriv (circleMap 0 R) t * (1 / circleMap 0 R t) = I := by
    have hn : circleMap 0 R t ≠ 0 := by simp [hr]
    rw [deriv_circleMap]
    field_simp
  simp only [arc, e, intervalIntegral.integral_const, sub_zero, real_smul]

theorem round_zero :
    arc 0 5 (2 * π) = 2 * π * I ∧
    arc 0 5 (-2 * π) = -2 * π * I ∧
    arc 0 5 (4 * π) = 4 * π * I ∧
    arc 3 1 (2 * π) = 0 * π * I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [centered _ _ (by norm_num)]
    push_cast
    rfl
  · rw [centered _ _ (by norm_num)]
    push_cast
    rfl
  · rw [centered _ _ (by norm_num)]
    push_cast
    rfl
  · have hd : DifferentiableOn ℂ (fun z : ℂ => 1/z) (closedBall 3 1) := by
      intro z hz
      have hn : z ≠ 0 := by
        rintro rfl
        norm_num [mem_closedBall, dist_zero_left] at hz
      exact (differentiableAt_const (1 : ℂ) |>.div (differentiableAt_id) hn).differentiableWithinAt
    rw [zero_mul, zero_mul]
    exact (hd.diffContOnCl_ball Set.Subset.rfl).circleIntegral_eq_zero zero_le_one

def HasPrimitive (f : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, ∀ z : ℂ, z ≠ 0 → HasDerivAt F (f z) z

private lemma unitObstruction (f : ℂ → ℂ) (h : ∀ z : ℂ, ‖z‖ = 1 → f z = 1/z) :
    ¬HasPrimitive f := by
  rintro ⟨F, hF⟩
  have hd (t : ℝ) : HasDerivAt (F ∘ circleMap 0 1) I t := by
    have hn : circleMap 0 1 t ≠ 0 := by simp
    have hu : ‖circleMap 0 1 t‖ = 1 := by simp
    have d := (hF _ hn).scomp t (hasDerivAt_circleMap 0 1 t)
    rw [h _ hu, smul_eq_mul, show circleMap 0 1 t * I * (1 / circleMap 0 1 t) = I by
      field_simp] at d
    exact d
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2 * π) (f := F ∘ circleMap 0 1) (f' := fun _ => I)
    (fun t _ => hd t) intervalIntegrable_const
  have hp : circleMap 0 1 (2 * π) = circleMap 0 1 0 :=
    by simpa only [zero_add] using periodic_circleMap 0 1 0
  simp [hp, real_smul, I_ne_zero, Real.pi_ne_zero] at e

theorem which_have_one :
    HasPrimitive (fun z => 1/z^2) ∧
    ¬HasPrimitive (fun z => 1/z) ∧
    ¬HasPrimitive (fun z => (z + 1)/z^2) ∧
    HasPrimitive Complex.cos ∧
    ¬HasPrimitive (fun z => conj z) := by
  have sq : HasPrimitive (fun z => 1/z^2) := by
    refine ⟨fun z => -z⁻¹, fun z hz => ?_⟩
    simpa only [id_eq, neg_div, neg_neg] using!
      ((hasDerivAt_id z).inv hz).neg
  have simple := unitObstruction (fun z => 1/z) (fun _ _ => rfl)
  refine ⟨sq, simple, ?_, ⟨Complex.sin, fun z _ => Complex.hasDerivAt_sin z⟩, ?_⟩
  · rintro ⟨F, hF⟩
    obtain ⟨G, hG⟩ := sq
    refine simple ⟨F - G, fun z hz => ?_⟩
    change HasDerivAt (F - G) (1/z) z
    rw [show 1/z = (z+1)/z^2 - 1/z^2 by field_simp; ring]
    exact (hF z hz).sub (hG z hz)
  · apply unitObstruction
    intro z hz
    rw [one_div, Complex.inv_eq_conj hz]

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip2.Holes
