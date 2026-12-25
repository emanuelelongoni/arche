import Arche.Lessons.First.W9Counting.Table
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim3

open Finset Arche.Lessons.First.W9Counting.Table

/-!
Certificate for the claim `m3` of `dev.comb.tally.double-count.two-ways`, the round table of the
section "Somebody is at least average".

The places are the numbers modulo `n`, counted clockwise, and the friend at the place `i` is called
`i`. Before the table top is turned, the card `c i` lies at the place `i`. A turn by `t` places clockwise
brings the card from the place `i - t` to the place `i`.
-/

/-- The friends who have the right card in front of them after a turn by `t` places. -/
def right {n : ℕ} [NeZero n] (c : Equiv.Perm (ZMod n)) (t : ZMod n) : Finset (ZMod n) :=
  {i | c (i - t) = i}

/-- The cards of the figure: at the places of `A B C D E F` lie `C E A F B D`. -/
def cards : ZMod 6 → ZMod 6 := ![2, 4, 0, 5, 1, 3]

/-- The claim `m3`. -/
theorem certificate :
    -- if every card is wrong, some turn makes at least two cards right
    (∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ c : Equiv.Perm (ZMod n), (∀ i, c i ≠ i) →
      ∃ t : ZMod n, 2 ≤ #(right c t)) ∧
    -- the figure: the cards are a permutation, all are wrong, and the numbers of right cards are
    -- `0, 0, 2, 2, 2, 0`
    (∃ c : Equiv.Perm (ZMod 6), (∀ i, c i = cards i) ∧ (∀ i, c i ≠ i) ∧
      #(right c 0) = 0 ∧ #(right c 1) = 0 ∧ #(right c 2) = 2 ∧ #(right c 3) = 2 ∧
      #(right c 4) = 2 ∧ #(right c 5) = 0) := by
  constructor
  · intro n _ hn c hc
    by_contra! few
    -- the rows are the friends, the columns the positions other than the present one
    let Y : Finset (ZMod n) := univ.erase 0
    let R : Finset (ZMod n × ZMod n) := {p ∈ univ ×ˢ Y | c (p.1 - p.2) = p.1}
    have hrow : ∀ i ∈ (univ : Finset (ZMod n)), 1 ≤ row Y R i := by
      intro i _
      refine card_pos.2 ⟨i - c.symm i, ?_⟩
      have ne : i - c.symm i ≠ 0 := by
        intro h
        apply hc (c.symm i)
        rw [Equiv.apply_symm_apply]
        exact sub_eq_zero.1 h
      simp [R, Y, ne]
    have hcol : ∀ t ∈ Y, col univ R t ≤ 1 := by
      intro t _
      refine le_trans (card_le_card fun i hi => ?_) (Nat.le_of_lt_succ (few t))
      simp only [R, mem_filter] at hi
      simp [right, hi.2.2]
    have h := (doubleCount (filter_subset _ _ : R ⊆ univ ×ˢ Y)).2.1 1 1 hrow hcol
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h
    omega
  · refine ⟨⟨cards, cards, by decide, by decide⟩, fun _ => rfl, ?_⟩
    decide

end Arche.Developments.TwoWays.Claim3
