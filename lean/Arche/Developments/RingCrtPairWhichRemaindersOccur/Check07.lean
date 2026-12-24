import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check07

open Polynomial

/-- Some integer polynomial takes the value `u` at `0` and `v` at `3`. -/
def Reached (u v : ℤ) : Prop := ∃ f : ℤ[X], f.eval 0 = u ∧ f.eval 3 = v

theorem three_dvd {u v : ℤ} (h : Reached u v) : (3 : ℤ) ∣ v - u := by
  obtain ⟨f, rfl, rfl⟩ := h
  simpa using sub_dvd_eval_sub (3 : ℤ) 0 f

/-- The pairs `(1, 7)`, `(5, 5)` and `(-1, 2)` are reached; `(2, 0)` and `(0, 1)` are not. -/
theorem certificate :
    (∃ f : ℤ[X], f.eval 0 = 1 ∧ f.eval 3 = 7) ∧
    ¬ (∃ f : ℤ[X], f.eval 0 = 2 ∧ f.eval 3 = 0) ∧
    (∃ f : ℤ[X], f.eval 0 = 5 ∧ f.eval 3 = 5) ∧
    ¬ (∃ f : ℤ[X], f.eval 0 = 0 ∧ f.eval 3 = 1) ∧
    (∃ f : ℤ[X], f.eval 0 = -1 ∧ f.eval 3 = 2) := by
  refine ⟨⟨C 2 * X + C 1, by simp, by norm_num [eval_add, eval_mul]⟩, ?_,
    ⟨C 5, by simp, by simp⟩, ?_, ⟨X - C 1, by simp, by norm_num [eval_sub]⟩⟩
  · intro h
    have := three_dvd h
    omega
  · intro h
    have := three_dvd h
    omega

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check07
