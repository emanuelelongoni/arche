import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Real Set

namespace Arche.Developments.UnderTheBell.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.integral.gaussian.under-the-bell`: the problem "In the
mirror". The powers are powers with a real exponent; `x ^ (0 : ℝ)` is `1` for every `x`, also for
`x = 0`, as the problem asks.
-/

/-- The sum of the two powers is positive in the first quarter. -/
theorem sum_pos {s x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 0 < sin x ^ s + cos x ^ s := by
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have hc : 0 ≤ cos x := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, pi_pos]) hx.2
  rcases hs.eq_or_lt with h | h
  · have : 0 < cos x := by
      refine lt_of_le_of_ne hc fun h' => ?_
      have := sin_sq_add_cos_sq x
      rw [← h, ← h'] at this
      norm_num at this
    linarith [rpow_nonneg hs s, rpow_pos_of_pos this s]
  · linarith [rpow_pos_of_pos h s, rpow_nonneg hc s]

/-- The claim `m8`, by the mirror `x ↦ π/2 - x` of the solution. -/
theorem certificate (s : ℝ) (hs : 0 ≤ s) :
    -- in the mirror the sine and the cosine change places
    ∫ x in (0 : ℝ)..π / 2, sin x ^ s / (sin x ^ s + cos x ^ s) =
      ∫ x in (0 : ℝ)..π / 2, cos x ^ s / (sin x ^ s + cos x ^ s) ∧
    -- the two areas together
    (∫ x in (0 : ℝ)..π / 2, sin x ^ s / (sin x ^ s + cos x ^ s)) +
      ∫ x in (0 : ℝ)..π / 2, cos x ^ s / (sin x ^ s + cos x ^ s) = π / 2 ∧
    -- the claim
    ∫ x in (0 : ℝ)..π / 2, sin x ^ s / (sin x ^ s + cos x ^ s) = π / 4 := by
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have c1 : Continuous fun x => sin x ^ s := continuous_sin.rpow_const fun _ => Or.inr hs
  have c2 : Continuous fun x => cos x ^ s := continuous_cos.rpow_const fun _ => Or.inr hs
  have ne : ∀ x ∈ uIcc 0 (π / 2), sin x ^ s + cos x ^ s ≠ 0 := by
    rw [uIcc_of_le hp]
    exact fun x hx => (sum_pos hx).ne'
  have i1 := (c1.continuousOn.div (c1.add c2).continuousOn ne).intervalIntegrable
    (μ := MeasureTheory.volume)
  have i2 := (c2.continuousOn.div (c1.add c2).continuousOn ne).intervalIntegrable
    (μ := MeasureTheory.volume)
  have m : ∫ x in (0 : ℝ)..π / 2, sin x ^ s / (sin x ^ s + cos x ^ s) =
      ∫ x in (0 : ℝ)..π / 2, cos x ^ s / (sin x ^ s + cos x ^ s) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun x => sin x ^ s / (sin x ^ s + cos x ^ s)) (π / 2)
    rw [sub_self, sub_zero] at h
    rw [← h]
    simp only [sin_pi_div_two_sub, cos_pi_div_two_sub, add_comm]
  have t : (∫ x in (0 : ℝ)..π / 2, sin x ^ s / (sin x ^ s + cos x ^ s)) +
      ∫ x in (0 : ℝ)..π / 2, cos x ^ s / (sin x ^ s + cos x ^ s) = π / 2 := by
    refine (intervalIntegral.integral_add i1 i2).symm.trans ?_
    have : ∫ x in (0 : ℝ)..π / 2, (sin x ^ s / (sin x ^ s + cos x ^ s) +
        cos x ^ s / (sin x ^ s + cos x ^ s)) = ∫ _ in (0 : ℝ)..π / 2, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [← add_div, div_self (ne x hx)]
    refine Eq.trans this ?_
    simp
  exact ⟨m, t, by linarith⟩

end Arche.Developments.UnderTheBell.Claim8
