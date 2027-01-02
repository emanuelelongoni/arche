import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! # A game in which the order matters

Certificate for `grp.letters.eg-aba`. -/

namespace Arche.Lessons.Next.N2Letters.OrderMatters

/-- The two letters. -/
inductive Letter | a | b
  deriving DecidableEq

open Letter

/-- The block `aba` stands in `w` between the words `l` and `r`. -/
def Block (w l r : List Letter) : Prop := w = l ++ [a, b, a] ++ r

/-- The move: a block `aba` is struck out. -/
def Move (w v : List Letter) : Prop := ∃ l r, Block w l r ∧ v = l ++ r

/-- A word is finished when it contains no block `aba`. -/
def Finished (w : List Letter) : Prop := ∀ l r, ¬ Block w l r

/-- A word with fewer than three letters is finished. -/
theorem finished_of_short {w : List Letter} (h : w.length < 3) : Finished w := by
  intro l r e
  have := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

/-- In `ababa` the block stands at the beginning and at the end, and nowhere else. -/
theorem blocks (l r : List Letter) :
    Block [a, b, a, b, a] l r ↔ (l = [] ∧ r = [b, a]) ∨ (l = [a, b] ∧ r = []) := by
  constructor
  · intro h
    match l, h with
    | [], h => simp_all [Block]
    | [x], h => simp [Block] at h
    | [x, y], h => simp_all [Block]
    | x :: y :: z :: l, h =>
      have := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

/-- `grp.letters.eg-aba`. In `ababa` the block stands exactly at the beginning and at the end;
striking out the first leaves `ba`, striking out the last leaves `ab`; both are finished, and they are
different. The two blocks share exactly the letter in the middle, with the number `2` when one counts
from `0`. In the game with a letter and its inverse, two pairs stand in `x x⁻¹ x`, at the beginning
and at the end, but every move leaves the word `x`. -/
theorem order_matters :
    (∀ l r, Block [a, b, a, b, a] l r ↔ (l = [] ∧ r = [b, a]) ∨ (l = [a, b] ∧ r = [])) ∧
    (∀ v, Move [a, b, a, b, a] v ↔ v = [b, a] ∨ v = [a, b]) ∧
    Finished [b, a] ∧ Finished [a, b] ∧ [b, a] ≠ [a, b] ∧
    Finset.Ico 0 3 ∩ Finset.Ico ([a, b].length) ([a, b].length + 3) = {2} ∧
    ∀ (X : Type*) (x : X) (c : Bool),
      [(x, c), (x, !c), (x, c)] = [] ++ (x, c) :: (x, !c) :: [(x, c)] ∧
      [(x, c), (x, !c), (x, c)] = [(x, c)] ++ (x, !c) :: (x, !!c) :: [] ∧
      ∀ v, FreeGroup.Red.Step [(x, c), (x, !c), (x, c)] v ↔ v = [(x, c)] := by
  refine ⟨blocks, fun v => ?_, finished_of_short (by simp), finished_of_short (by simp), by simp,
    by decide, fun X x c => ⟨rfl, by simp, fun v => ⟨fun h => ?_, ?_⟩⟩⟩
  · constructor
    · rintro ⟨l, r, h, rfl⟩
      rcases (blocks l r).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨[], [b, a], rfl, rfl⟩, ⟨[a, b], [], rfl, rfl⟩]
  · generalize hw : [(x, c), (x, !c), (x, c)] = w at h
    obtain @⟨l, r, y, d⟩ := h
    match l, hw with
    | [], hw =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hw
      obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := hw
      rfl
    | [z], hw =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
      obtain ⟨rfl, -, -, rfl⟩ := hw
      rfl
    | z :: z' :: l, hw =>
      have := congrArg List.length hw
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
  · rintro rfl
    exact FreeGroup.Red.Step.not (L₁ := []) (L₂ := [(x, c)])

end Arche.Lessons.Next.N2Letters.OrderMatters
