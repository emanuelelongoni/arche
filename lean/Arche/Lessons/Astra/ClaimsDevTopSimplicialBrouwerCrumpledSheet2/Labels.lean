import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Labels
-- A coordinate face is specified by the indices allowed to carry mass.
def onFace (x : Fin 3 → ℝ) (s : Finset (Fin 3)) :=
  ∀ i, i ∉ s → x i = 0

theorem side (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (total : ∑ i, x i = 1)
    (side : x 1 = 0) (noncorner : ∀ i, x i ≠ 1) :
    IsLeast {s | onFace x s} {0,2} ∧
    ∀ i, 0 < x i ↔ i = 0 ∨ i = 2 := by
  simp [Fin.sum_univ_succ,side] at total
  have p : 0 < x 0 := lt_of_le_of_ne (hx 0) (fun h => noncorner 2 (by linarith))
  have q : 0 < x 2 := lt_of_le_of_ne (hx 2) (fun h => noncorner 0 (by linarith))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    fin_cases i <;> simp_all
  · intro s hs i hi
    by_contra no
    have z := (show onFace x s from hs) i no
    simp at hi
    rcases hi with rfl|rfl <;> linarith
  · intro i
    fin_cases i <;> simp [p,q,side]

theorem allowed :
    let x : Fin 3 → ℝ := ![1/2,1/3,1/6]
    let y : Fin 3 → ℝ := ![1/3,1/2,1/6]
    y 0 < x 0 ∧ x 1 < y 1 ∧ y 2 = x 2 ∧
    ∀ i, (0 < x i ∧ y i ≤ x i) ↔ i = 0 ∨ i = 2 := by
  dsimp
  refine ⟨by norm_num,by norm_num,rfl,?_⟩
  intro i
  fin_cases i <;> norm_num
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet2.Labels
