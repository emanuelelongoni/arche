import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Chance

open Finset

/-- A pattern records exactly the positions where the answer was right. -/
def patterns : Finset (Finset (Fin 12)) := (univ : Finset (Fin 12)).powerset

def exactScore (k : ℕ) := patterns.filter fun s => s.card = k

def passes := patterns.filter fun s => 10 ≤ s.card

lemma score (k : ℕ) : (exactScore k).card = Nat.choose 12 k := by
  simp [exactScore, patterns]

lemma combined : passes.card = 79 := by
  have decomp : passes = exactScore 10 ∪ exactScore 11 ∪ exactScore 12 := by
    ext s
    have hs : s.card ≤ 12 := by simpa using card_le_univ s
    simp only [passes, exactScore, mem_filter, mem_union]
    grind
  have disj {i j : ℕ} (hne : i ≠ j) : Disjoint (exactScore i) (exactScore j) := by
    refine disjoint_left.mpr fun s h h' => hne ?_
    exact (mem_filter.mp h).2.symm.trans (mem_filter.mp h').2
  rw [decomp, card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disj (by decide), disj (by decide)⟩), card_union_of_disjoint (disj (by decide)),
    score, score, score]
  decide

theorem chance :
    patterns.card = 4096 ∧ (exactScore 12).card = 1 ∧ (exactScore 11).card = 12 ∧
    (exactScore 10).card = 66 ∧ passes.card = 79 ∧
    let p := (passes.card : ℚ) / patterns.card
    p = 79/4096 ∧ 0.88 < 46*p ∧ 46*p < 0.89 ∧ 0.84 < 44*p ∧ 44*p < 0.85 ∧
    0.22 < 1 - (1-p)^46 - 46*p*(1-p)^45 ∧ 1 - (1-p)^46 - 46*p*(1-p)^45 < 0.23 := by
  have total : patterns.card = 4096 := by norm_num [patterns]
  refine ⟨total, (score 12).trans (by decide), (score 11).trans (by decide),
    (score 10).trans (by decide), combined, ?_⟩
  norm_num [combined, total]

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb1.Chance
