/-
The statement alone. Its proof is not in this repository, and this file is not compiled here.

Proof      https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean, module OAI.MeasureTheory.DyadicAvoidance.Main
Statement  ComparatorChallenges.DyadicAvoidance there, copied below without a change
Theorem    OAI.Problem310.dyadic_affine_avoidance, in the namespace OAI.Problem310
Compiled   with leanprover/lean4:v4.34.1, the version that the project pins
Accepted   2026-12-28, by tools/lean_elsewhere.py: the same statement, no axiom but Classical.choice, Quot.sound, propext,
           the proof checked from nothing by Lean default, Lean paranoid, con-leche, con-ron, nanoda
-/
import Mathlib

namespace OAI

noncomputable section

namespace Problem310

def dyadicPoint (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n

theorem dyadic_affine_avoidance :
    ∀ η : ℝ, 0 < η → η < 1 → ∃ E : Set ℝ,
      E ⊆ Set.Icc (0 : ℝ) 1 ∧ IsCompact E ∧
      MeasureTheory.volume E > ENNReal.ofReal (1 - η) ∧
      ∀ x s : ℝ, s ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧
        x + s * dyadicPoint n ∉ E := by
  sorry

end Problem310

end

end OAI
