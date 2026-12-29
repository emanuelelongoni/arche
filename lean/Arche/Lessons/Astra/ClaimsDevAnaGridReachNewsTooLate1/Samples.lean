import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Samples

open Shared

theorem translate (n : ℕ) (hn : casesN n) (j : ℤ) :
    mesh n (j - (↑(n/2 : ℕ) : ℤ)) = mesh n j - 1/4 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num [mesh] <;> ring

/-- On each of the five meshes, doubling the phase of a nonzero sample gives,
up to sign, an exact multiple of π/64. -/
theorem sample (c : ℕ → ℤ)
    (bound : ∀ i : ℕ, i ≤ 64 → |(c i : ℝ) - 10^40 * Real.cos (Real.pi * i / 64)| ≤ 1)
    (n : ℕ) (hn : casesN n) (j : ℤ) :
    |(initial c n j : ℝ) - D * hump (mesh n j)| ≤ 1 := by
  have hn0 : 0 < n := by unfold casesN at hn; omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hdiv : n ∣ 160 := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have ha : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have support : |mesh n j| < 0.2 ↔ 5*j.natAbs < 2*n := by
    rw [mesh, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)*n), ← ha,
      div_lt_iff₀ (by positivity)]
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    constructor <;> intro <;> linarith
  unfold initial hump
  simp only [support]
  split_ifs with hj
  · let i := 160*j.natAbs/n
    have hi : i*n = 160*j.natAbs := Nat.div_mul_cancel (dvd_mul_of_dvd_left hdiv _)
    have h64 : i ≤ 64 := le_of_mul_le_mul_right (by rw [hi]; omega : i*n ≤ 64*n) hn0
    have hr : (i : ℝ)*n = 160*(j.natAbs : ℝ) := by exact_mod_cast hi
    have he : Real.pi * i / 64 = |2*(Real.pi * mesh n j / 0.4)| := by
      rw [mesh, abs_mul, abs_div, abs_mul, abs_div, abs_of_pos Real.pi_pos,
        abs_of_pos (by positivity : 0 < (2:ℝ)*n), ← ha]
      norm_num
      field_simp
      rw [← ha]
      linear_combination 2 * hr
    have hb := bound i h64
    rw [he, Real.cos_abs, Real.cos_two_mul] at hb
    unfold D
    push_cast
    dsimp [i] at hb
    convert hb using 2
    ring
  · simp

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Samples
