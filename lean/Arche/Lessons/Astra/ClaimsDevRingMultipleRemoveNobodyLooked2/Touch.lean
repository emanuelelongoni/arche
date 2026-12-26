import Mathlib
open Polynomial
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Touch

def vanishes (f : ℝ[X]) : Prop := f.eval 1 = 0 ∧ f.derivative.eval 1 = 0

theorem criterion (f : ℝ[X]) : vanishes f ↔ (X - 1)^2 ∣ f := by
  have root (g : ℝ[X]) : g.eval 1 = 0 ↔ (X - 1) ∣ g := by
    simpa [IsRoot] using (dvd_iff_isRoot (p := g) (a := 1)).symm
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (root f).mp h.1
    have d := h.2
    rw [hg, derivative_mul] at d
    have e : g.eval 1 = 0 := by simpa using d
    obtain ⟨k, rfl⟩ := (root g).mp e
    exact ⟨k, by rw [hg]; ring⟩
  · rintro ⟨g, rfl⟩
    simp [vanishes, derivative_mul, derivative_pow]

theorem touch_or_cross :
    ¬ vanishes (X^2 - 1) ∧ vanishes (X^3 - X^2 - X + 1) ∧
    ¬ vanishes (X^3 - 1) ∧ vanishes (X^2 - 2*X + 1) ∧ ¬ vanishes (X^2 + 1) ∧
    (X^2 - 1 : ℝ[X]) = (X-1)*(X+1) ∧
    (X^3 - X^2 - X + 1 : ℝ[X]) = (X-1)^2*(X+1) ∧
    (X^3 - 1 : ℝ[X]) = (X-1)*(X^2+X+1) ∧
    (X^2 - 2*X + 1 : ℝ[X]) = (X-1)^2 ∧
    (X^2 + 1 : ℝ[X]).eval 1 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by ring, by ring, by ring, by ring, ?_⟩ <;>
    norm_num [vanishes, derivative_mul, derivative_pow, map_ofNat]

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Touch
