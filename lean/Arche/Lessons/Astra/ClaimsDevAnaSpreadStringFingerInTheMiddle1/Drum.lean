import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Drum
open Real
theorem certificate : ¬ ∃ s : ℝ, s ≠ 0 ∧ cos (√2*s) = 1 ∧ cos (√5*s) = 1 := by
  rintro ⟨s,hs,a,b⟩
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp a
  obtain ⟨m,hm⟩ := (cos_eq_one_iff _).mp b
  have nz : (n:ℝ) ≠ 0 := by
    intro z
    rw [z,zero_mul] at hn
    exact (mul_ne_zero (by positivity) hs) hn.symm
  have irr : Irrational (√10) := by
    rw [irrational_sqrt_ofNat_iff]
    rintro ⟨k,hk⟩
    by_cases h : k ≤ 3
    · interval_cases k <;> norm_num at hk
    · nlinarith
  apply irr.ne_rational (2*m) n
  rw [show (10:ℝ) = 2*5 by norm_num, sqrt_mul (by norm_num),eq_div_iff nz]
  push_cast
  apply mul_right_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [mul_assoc,hn,mul_assoc 2 (m:ℝ),hm]
  linear_combination √5*s * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
end Arche.Lessons.Astra.ClaimsDevAnaSpreadStringFingerInTheMiddle1.Drum
