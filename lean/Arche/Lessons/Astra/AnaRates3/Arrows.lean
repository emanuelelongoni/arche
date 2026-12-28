import Mathlib

namespace Arche.Lessons.Astra.AnaRates3.Arrows

open Real
noncomputable section

def S (n : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, Complex.exp (↑(-((j:ℝ)*s)) * Complex.I)

def arrow (s : ℝ) := Complex.exp (↑(-s) * Complex.I)

lemma chord (s : ℝ) : ‖arrow s - 1‖ = 2 * |sin (s/2)| := by
  rw [arrow, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), neg_div, sin_neg, abs_neg]

lemma sine_zero (s : ℝ) : sin (s/2) = 0 ↔ ∃ k : ℤ, s = k * (2*π) := by
  rw [sin_eq_zero_iff]
  exact ⟨fun ⟨k,h⟩ => ⟨k,by linarith⟩,fun ⟨k,h⟩ => ⟨k,by linarith⟩⟩

lemma turn (s : ℝ) : arrow s = 1 ↔ ∃ k : ℤ, s = k * (2*π) := by
  rw [← sub_eq_zero, ← norm_eq_zero, chord, ← sine_zero]
  simp

lemma power (j : ℕ) (s : ℝ) : arrow s ^ j = arrow (j*s) := by
  rw [arrow, arrow, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

lemma width (n : ℕ) (s : ℝ) :
    ((∃ k : ℤ, s = k * (2*π)) → ‖S n s‖ = n) ∧
    ((¬ ∃ k : ℤ, s = k * (2*π)) → ‖S n s‖ = |sin (n*s/2) / sin (s/2)|) := by
  have he : S n s = ∑ j ∈ Finset.range n, arrow s ^ j := by
    simp_rw [power]
    rfl
  rw [he]
  constructor
  · intro hm
    simp [(turn s).mpr hm]
  · intro hm
    rw [geom_sum_eq (mt (turn s).mp hm), power, norm_div, chord, chord, abs_div]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

lemma pair (s : ℝ) : ‖S 2 s‖ = 2 * |cos (s/2)| := by
  by_cases hm : ∃ k : ℤ, s = k * (2*π)
  · have hs := (sine_zero s).mpr hm
    have hc : |cos (s/2)| = 1 := by
      have h := sin_sq_add_cos_sq (s/2)
      rw [hs] at h
      nlinarith [sq_abs (cos (s/2)), abs_nonneg (cos (s/2))]
    rw [(width 2 s).1 hm,hc]
    norm_num
  · have hs := mt (sine_zero s).mp hm
    rw [(width 2 s).2 hm,Nat.cast_ofNat,show 2*s/2 = 2*(s/2) by ring,sin_two_mul,
      show 2*sin (s/2)*cos (s/2)/sin (s/2) = 2*cos (s/2) by field_simp,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]

end
end Arche.Lessons.Astra.AnaRates3.Arrows
