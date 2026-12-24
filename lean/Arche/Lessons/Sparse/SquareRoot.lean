import Arche.Lessons.Sparse.Welch

/-! `x.ana.sparse.square-root`: how far the condition on the coherence can reach. -/

namespace Arche.Lessons.Sparse.SquareRoot

open Shared CoherenceRecovery

variable {m n : ℕ}

/-- Step 1: for `n ≥ 2m` the coherence is at least `1/√(2m)`. -/
lemma coherence_large (hm : 1 ≤ m) (hn : 2 * m ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : UnitColumns A) {μ : ℝ} (hμ : IsCoherence A μ) : 1 / √(2 * m) ≤ μ := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : 2 * (m : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ (n : ℝ) - m := by linarith
  have w := (Welch.welch hm (by omega) (by omega) A hA hμ).1
  have h1 : ((n : ℝ) - m) / (m * n) ≤ ((n : ℝ) - m) / (m * (n - 1)) :=
    div_le_div_of_nonneg_left hd (mul_pos (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have h2 : 1 / (2 * (m : ℝ)) ≤ ((n : ℝ) - m) / (m * n) := by
    rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (by linarith))]
    nlinarith
  calc 1 / √(2 * m) = √(1 / (2 * m)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ √(((n : ℝ) - m) / (m * (n - 1))) := Real.sqrt_le_sqrt (h2.trans h1)
    _ ≤ μ := w

/-- `x.ana.sparse.square-root.solution`. If `n ≥ 2m` and `(2s-1) μ(A) < 1`, then
`s < (1 + √(2m)) / 2`. -/
theorem squareRoot (hm : 1 ≤ m) (hn : 2 * m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : UnitColumns A) {μ : ℝ} (hμ : IsCoherence A μ) :
    1 / √(2 * m) ≤ μ ∧
    ∀ s : ℕ, 1 ≤ s → (2 * (s : ℝ) - 1) * μ < 1 → (s : ℝ) < 1 / 2 * (1 + √(2 * m)) := by
  have h1 := coherence_large hm hn hA hμ
  refine ⟨h1, fun s _ hs => ?_⟩
  have hr : 0 < √(2 * (m : ℝ)) := Real.sqrt_pos.mpr (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have hμ0 : 0 < μ := (by positivity : 0 < 1 / √(2 * (m : ℝ))).trans_le h1
  -- Step 2
  have h2 : 2 * (s : ℝ) - 1 < 1 / μ := (lt_div_iff₀ hμ0).mpr hs
  have h3 : 1 / μ ≤ √(2 * m) := (one_div_le hr hμ0).mp h1
  linarith

end Arche.Lessons.Sparse.SquareRoot
