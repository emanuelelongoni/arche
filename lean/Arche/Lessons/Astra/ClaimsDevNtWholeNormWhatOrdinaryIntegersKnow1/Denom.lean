import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Denom

/-- Dividing the conjugate by the common factor gives a witness. Conversely,
Bézout's identity forces the norm to divide every admissible m times that factor. -/
theorem denom (a b d : ℤ) (h : a^2-d*b^2 ≠ 0) :
    IsLeast {m : ℤ | 1 ≤ m ∧ ∃ x y : ℤ, a*x+d*b*y = m ∧ b*x+a*y = 0}
      (((a^2-d*b^2).natAbs : ℤ) / (a.gcd b : ℤ)) := by
  let N := a^2 - d*b^2
  let g : ℤ := a.gcd b
  have gp : 0 < g := by
    have ne : a.gcd b ≠ 0 := by
      intro e
      obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp e
      simp at h
    unfold g
    exact_mod_cast Nat.pos_of_ne_zero ne
  have da : g ∣ a := Int.gcd_dvd_left a b
  have db : g ∣ b := Int.gcd_dvd_right a b
  have dn : g ∣ N := dvd_sub (dvd_pow da (by decide)) (dvd_mul_of_dvd_right
    (dvd_pow db (by decide)) d)
  have dn' : g ∣ (N.natAbs : ℤ) := by
    rw [← Int.sign_mul_self]
    exact dvd_mul_of_dvd_right dn _
  have eq := Int.ediv_mul_cancel dn'
  have pos : 0 < (N.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr h
  constructor
  · refine ⟨?_, N.sign * (a / g), -(N.sign * (b / g)), ?_, ?_⟩
    · have hp : 0 < (N.natAbs : ℤ) / g := by
        apply pos_of_mul_pos_left _ gp.le
        rwa [eq]
      exact hp
    · apply mul_right_cancel₀ gp.ne'
      rw [eq, ← Int.sign_mul_self]
      calc
        _ = N.sign * (a * (a / g * g) - d*b * (b / g * g)) := by ring
        _ = _ := by rw [Int.ediv_mul_cancel da, Int.ediv_mul_cancel db]; unfold N; ring
    · apply mul_right_cancel₀ gp.ne'
      calc
        _ = N.sign * (b * (a / g * g) - a * (b / g * g)) := by ring
        _ = _ := by rw [Int.ediv_mul_cancel da, Int.ediv_mul_cancel db]; ring
  · rintro m ⟨hm,x,y,e,z⟩
    have dx : N*x = a*m := by unfold N; linear_combination a*e - d*b*z
    have dy : N*y = -(b*m) := by unfold N; linear_combination a*z - b*e
    have divides : N ∣ m*g := by
      refine ⟨x * a.gcdA b - y * a.gcdB b, ?_⟩
      rw [mul_sub, ← mul_assoc, dx, ← mul_assoc, dy, show g = _ from Int.gcd_eq_gcd_ab a b]
      ring
    have bound := Int.le_of_dvd (mul_pos (show 0 < m by omega) gp)
      (show (N.natAbs : ℤ) ∣ m*g by rw [Int.natCast_natAbs, abs_dvd]; exact divides)
    apply le_of_mul_le_mul_right _ gp
    rwa [eq]

end Arche.Lessons.Astra.ClaimsDevNtWholeNormWhatOrdinaryIntegersKnow1.Denom
