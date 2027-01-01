import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesBlocksOverTheEdge1.Books

/-- Book 1 is indexed by 0. -/
def Feasible (d : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧
  d 0 ≤ 1/2 ∧
  d 0 + 2*d 1 ≤ 2/2 ∧
  d 0 + 2*d 1 + 3*d 2 ≤ 3/2 ∧
  d 0 + 2*d 1 + 3*d 2 + 4*d 3 ≤ 4/2

noncomputable def best (i : Fin 4) : ℝ := 1 / (2 * ((i.val : ℝ) + 1))

theorem certificate :
    Feasible best ∧ (∑ i, best i) = 25/24 ∧
    (∀ d : Fin 4 → ℝ, Feasible d →
      (∑ i, d i) ≤ 25/24 ∧ ((∑ i, d i) = 25/24 ↔ d = best)) ∧
    (∀ (i : Fin 4) (x : ℝ), best i < x → ¬ Feasible (Function.update best i x)) := by
  have hb : Feasible best := by
    refine ⟨fun i => ?_, ?_⟩
    · unfold best; positivity
    · norm_num [best]
  have hs : (∑ i, best i) = 25/24 := by norm_num [Fin.sum_univ_succ, best]
  have bound : ∀ d : Fin 4 → ℝ, Feasible d → (∑ i, d i) ≤ 25/24 ∧
      ((∑ i, d i) = 25/24 ↔ d = best) := by
    rintro d ⟨_, h₁, h₂, h₃, h₄⟩
    refine ⟨?_, ?_, fun h => h.symm ▸ hs⟩
    · simp only [Fin.sum_univ_four]
      linarith
    · intro he
      rw [Fin.sum_univ_four] at he
      funext i
      fin_cases i <;> norm_num [best] <;> linarith
  refine ⟨hb, hs, bound, ?_⟩
  intro i x hx h
  have hlt : (∑ j, best j) < ∑ j, Function.update best i x j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · simpa [hj] using hx.le
      · simp [hj]
    · exact ⟨i, Finset.mem_univ _, by simpa using hx⟩
  exact hlt.not_ge ((bound _ h).1.trans hs.ge)

end Arche.Lessons.Astra.ClaimsDevAnaSeriesBlocksOverTheEdge1.Books
