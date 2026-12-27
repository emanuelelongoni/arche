import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ChemShapes1.Found
abbrev I := Fin 3
-- Index bottles by their true names, in order opposite, neighbours, one between.
def Fits (n : I → ℕ) (p : Equiv.Perm I) := ∀ i, n i ≤ (p i).val + 1

theorem certificate (n : I → ℕ) (actual : ∀ i : I, Finset (Fin (i.val + 1)))
    (observed : ∀ i : I, n i = (actual i).card) (pos : ∀ i, 1 ≤ n i) :
    Fits n 1 ∧ ((∀ p, Fits n p → p = 1) ↔
      ∃ q : Equiv.Perm I, ∀ i, n i = (q i).val + 1) := by
  have bound : Fits n 1 := by
    intro i
    rw [observed]
    simpa using Finset.card_le_univ (actual i)
  refine ⟨bound, ?_, ?_⟩
  · intro h
    have a := bound 0
    have b := bound 1
    have c := bound 2
    norm_num at a b c
    have three : n 2 = 3 := by
      by_contra hn
      have e := h (Equiv.swap 1 2) (by
        intro i
        fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> omega)
      exact (by decide : Equiv.swap (1 : I) 2 ≠ 1) e
    have two : n 1 = 2 := by
      by_contra hn
      have e := h (Equiv.swap 0 1) (by
        intro i
        fin_cases i <;> norm_num [Equiv.swap_apply_def] <;> omega)
      exact (by decide : Equiv.swap (0 : I) 1 ≠ 1) e
    refine ⟨1, ?_⟩
    have := pos 0
    intro i
    fin_cases i <;> norm_num <;> omega
  · rintro ⟨q,hq⟩ p hp
    have force (q r : Equiv.Perm I) (h : ∀ i, (q i).val ≤ (r i).val) : q = r := by
      have e : ∀ x y : Equiv.Perm I, (∀ i, (x i).val ≤ (y i).val) → x = y := by decide +kernel
      exact e q r h
    exact (force q p (fun i => Nat.le_of_succ_le_succ ((hq i).symm.le.trans (hp i)))).symm.trans
      (force q 1 (fun i => Nat.le_of_succ_le_succ ((hq i).symm.le.trans (bound i))))
end Arche.Lessons.Astra.ChemShapes1.Found
