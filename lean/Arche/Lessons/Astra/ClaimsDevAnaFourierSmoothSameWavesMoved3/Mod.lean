import Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.FourierPointwise.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Mod

/-- At each twelfth of a turn, shifting the frequency by twelve adds whole turns. -/
theorem same (n m i : ℕ) (h : n % 12 = m % 12) :
    wave (-(n : ℤ)) ((i : ℝ) / 12) = wave (-(m : ℤ)) ((i : ℝ) / 12) := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (m : ℤ) = n + 12 * q :=
    ⟨((m / 12 : ℕ) : ℤ) - ((n / 12 : ℕ) : ℤ), by omega⟩
  rw [wave, wave, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨q * i, ?_⟩
  rw [hq]
  push_cast
  ring

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Mod
