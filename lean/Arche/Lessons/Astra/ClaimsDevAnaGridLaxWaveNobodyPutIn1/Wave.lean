import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Wave

open scoped Real

noncomputable section

def z (N : ℕ) : ℂ := ⟨1, -(Real.sin (2*Real.pi/N)/2)⟩

/-- Use integer indices on the periodic extension, so both neighbours are literal shifts. -/
def row (N : ℕ) : ℕ → ℤ → ℝ
  | 0, j => Real.sin (2*π*j/N)
  | k+1, j => row N k j - (1/4) * (row N k (j+1) - row N k (j-1))

def error (N j : ℕ) :=
  |row N N j - Real.sin (2*π*((j:ℝ) - (N:ℝ)/2)/N)|

/-- The iterate lives on the ring, all errors in one period are below hi,
and one of them is above lo. Thus the maximum lies strictly between the bounds. -/
def Good (N : ℕ) (lo hi : ℝ) : Prop :=
  (∀ k : ℕ, Function.Periodic (row N k) (N:ℤ)) ∧
  (∀ j : ℕ, j < N → error N j < hi) ∧ (∃ j : ℕ, j < N ∧ lo < error N j)

private theorem periodic {N : ℕ} (hN : (N:ℝ) ≠ 0) (k : ℕ) :
    Function.Periodic (row N k) (N:ℤ) := by
  induction k with
  | zero =>
    intro j
    simp only [row, Int.cast_add, Int.cast_natCast]
    rw [show 2*π*((j:ℝ)+N)/N = 2*π*j/N + 2*π by field_simp; ring,
      Real.sin_add_two_pi]
  | succ k ih =>
    intro j
    rw [row, row, show j + (N:ℤ) + 1 = j+1+N by abel,
      show j + (N:ℤ) - 1 = j-1+N by abel, ih, ih, ih]

private def phase (N : ℕ) (j : ℤ) : ℂ :=
  ⟨Real.cos (2*π*j/N), Real.sin (2*π*j/N)⟩

private theorem unit (N : ℕ) (j : ℤ) : ‖phase N j‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow]
  simpa only [phase, sq] using Real.cos_sq_add_sin_sq (2*π*j/N)

private theorem mode (N k : ℕ) (j : ℤ) :
    row N k j = (z N ^ k * phase N j).im := by
  induction k generalizing j with
  | zero => simp [row, phase]
  | succ k ih =>
    rw [row, ih, ih, ih, pow_succ]
    have plus : 2*π*(((j+1:ℤ):ℝ))/N = 2*π*j/N + 2*π/N := by push_cast; ring
    have minus : 2*π*(((j-1:ℤ):ℝ))/N = 2*π*j/N - 2*π/N := by push_cast; ring
    simp only [Complex.mul_im, Complex.mul_re, phase, plus, minus,
      Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    unfold z
    dsimp
    ring

private theorem error_eq {N : ℕ} (hN : (N:ℝ) ≠ 0) (j : ℕ) :
    error N j = |((1+z N^N)*phase N j).im| := by
  have shift : 2*π*((j:ℝ)-N/2)/N = 2*π*j/N - π := by field_simp; ring
  rw [error, shift, Real.sin_sub_pi, mode, add_mul, one_mul, Complex.add_im, sub_neg_eq_add, add_comm]
  simp [phase]

theorem good (N q : ℕ) (hq : N = 4*(q+1)) (lo hi : ℝ) (hu : ‖1+z N ^ N‖ < hi)
    (hl : ((1+z N ^ N) * (⟨Real.sin (2*Real.pi/N), Real.cos (2*Real.pi/N)⟩ : ℂ)).im < -lo) :
    Good N lo hi := by
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine ⟨periodic hN, fun j _ => ?_, q, by omega, ?_⟩
  · rw [error_eq hN]
    apply lt_of_le_of_lt (Complex.abs_im_le_norm _)
    rwa [norm_mul, unit, mul_one]
  · have hn : (N:ℝ) = 4*((q:ℝ)+1) := by exact_mod_cast hq
    have angle : 2*π*((q:ℤ):ℝ)/N = π/2 - 2*π/N := by
      rw [Int.cast_natCast]
      field_simp
      rw [hn]
      ring
    rw [error_eq hN, phase, angle, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    exact lt_of_lt_of_le (by linarith : lo < -((1+z N ^ N) * (⟨Real.sin (2*Real.pi/N), Real.cos (2*Real.pi/N)⟩ : ℂ)).im) (neg_le_abs _)

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Wave
