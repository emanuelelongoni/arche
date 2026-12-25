import Arche.Lessons.Heights.Paving

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim6

open Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Paving

/-!
Certificate for the claim `m6` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"A yard with a missing stone".

`grid a b` is the graph of the corners `(i, j)` with `0 ≤ i ≤ a` and `0 ≤ j ≤ b`, and `around i j` is
the closed walk around the square with the lower left corner `(i, j)`, counterclockwise.
-/

/-- `d` are differences on the grid with the sum `0` around every square, except perhaps around the
square `Q` with the lower left corner `(p, q)`. -/
def OneMissing {a b : ℕ} {A : Type*} [AddCommGroup A] (p q : ℕ)
    (d : Place a b → Place a b → A) : Prop :=
  IsDiff (grid a b) d ∧
    ∀ i j hi hj, (i, j) ≠ (p, q) → sum d (around (a := a) (b := b) i j hi hj) = 0

/-- The claim `m6`, for every grid, every square `Q` in it and every abelian group. -/
theorem certificate (a b p q : ℕ) (hp : p + 1 ≤ a) (hq : q + 1 ≤ b) (A : Type*) [AddCommGroup A] :
    (∀ d d' : Place a b → Place a b → A, OneMissing p q d → OneMissing p q d' →
      (FromHeights (grid a b) (fun x y => d x y - d' x y) ↔
        sum d (around p q hp hq) = sum d' (around p q hp hq))) ∧
    (∀ s : A, ∃ d : Place a b → Place a b → A, OneMissing p q d ∧
      sum d (around p q hp hq) = s) := by
  obtain ⟨-, one, every⟩ := paving a b A
  refine ⟨fun d d' h h' => ?_, fun s => ?_⟩
  · rw [← sub_eq_zero (a := sum d _), ← sum_sub]
    refine (one _ (fun x y e => ?_) p q hp hq _ (fun i j hi hj hne => ?_) rfl).2
    · simp only [h.1 x y e, h'.1 x y e]
      abel
    · rw [sum_sub, h.2 i j hi hj hne, h'.2 i j hi hj hne, sub_self]
  · obtain ⟨d, h1, h2, h3⟩ := every p q hp hq s
    exact ⟨d, ⟨h1, h2⟩, h3⟩

end Arche.Developments.WhichSignIsWrong.Claim6
