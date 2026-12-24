import Mathlib
import Arche.Lessons.FiniteChance.Deviations

noncomputable section
namespace Arche.Lessons.FiniteChance.SecondMoment
open Finset Arche.Lessons.FiniteChance.Space

open Arche.Lessons.FiniteChance.Deviations

/-- prob.finite.second-moment.proof, for nonnegative integer values. -/
theorem bounds {Ω : Type} [Fintype Ω] (p : Law Ω) (N : Ω → ℕ)
    (h : 0 < E p (fun i => (N i : ℝ))) :
    let X := fun i => (N i : ℝ)
    P p (fun i => N i = 0) ≤ variance p X / E p X ^ 2 ∧
    E p X ^ 2 / E p (fun i => X i ^ 2) ≤ P p (fun i => 1 ≤ N i) ∧
    P p (fun i => 1 ≤ N i) ≤ E p X := by
  intro X
  change 0 < E p X at h
  have first := chebyshev p X h
  refine ⟨le_trans (eventMono p ?_) first, ?_, ?_⟩
  · intro i hi
    simp [show X i = 0 by simp [X,hi],abs_of_pos h]
  · let Y := fun i => if 1 ≤ N i then (1:ℝ) else 0
    have xy (i) : X i * Y i = X i := by
      by_cases a : 1 ≤ N i
      · simp [Y,a]
      · simp [Y,X,show N i = 0 by omega]
    have yy (i) : Y i ^ 2 = Y i := by unfold Y; split <;> norm_num
    have cs := sum_mul_sq_le_sq_mul_sq univ
      (fun i => X i * Real.sqrt (p.w i)) (fun i => Y i * Real.sqrt (p.w i))
    have step (i) : X i * Real.sqrt (p.w i) * (Y i * Real.sqrt (p.w i)) =
        X i * p.w i := by
      rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (p.pos i),xy]
    simp only [step,mul_pow,Real.sq_sqrt (p.pos _),yy] at cs
    change E p X ^ 2 ≤ E p (fun i => X i ^ 2) * E p Y at cs
    have pos : 0 < E p (fun i => X i ^ 2) := by
      apply lt_of_lt_of_le h
      apply mono
      intro i
      unfold X
      exact_mod_cast (show N i ≤ N i ^ 2 by nlinarith)
    rw [div_le_iff₀ pos,mul_comm]
    convert cs using 1
    unfold P Y
    congr 2
    ext i
    by_cases h' : 1 ≤ N i <;> simp [h']
  · simpa [X] using markov p X (by intro i; unfold X; positivity) (show (0:ℝ) < 1 by norm_num)
end Arche.Lessons.FiniteChance.SecondMoment
