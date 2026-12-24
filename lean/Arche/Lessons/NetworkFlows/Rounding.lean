import Arche.Lessons.NetworkFlows.Circulation

/-!
# Rounding a table (x.comb.flows.rounding.solution)

The points are the rows `inl (inl i)`, the columns `inl (inr j)`, the source `inr true` and the sink
`inr false`.
-/

namespace Arche.Lessons.NetworkFlows.Rounding
open Finset
open Arche.Lessons.Matchings.Flow (net real)
open Arche.Lessons.NetworkFlows.Circulation (Circ integral)

variable {p q : ℕ}

abbrev Point (p q : ℕ) := (Fin p ⊕ Fin q) ⊕ Bool

/-- The table with its sums as a function on the pairs of points. -/
def table (a : Fin p → Fin q → ℝ) : Point p q → Point p q → ℝ
  | .inr true, .inl (.inl i) => ∑ j, a i j
  | .inl (.inl i), .inl (.inr j) => a i j
  | .inl (.inr j), .inr false => ∑ i, a i j
  | .inr false, .inr true => ∑ i, ∑ j, a i j
  | _, _ => 0

/-- Step 1. All balances are zero. -/
lemma table_net (a : Fin p → Fin q → ℝ) (x : Point p q) : net (table a) x = 0 := by
  rcases x with (i | j) | (_ | _) <;>
    simp [net, table, Fintype.sum_sum_type]
  · rw [sum_comm]
    ring

/-- `n` is a rounded value of `r`. -/
def Rounded (r : ℝ) (n : ℤ) := n = ⌊r⌋ ∨ n = ⌈r⌉

lemma rounded {r : ℝ} {n : ℤ} (h : ⌊r⌋ ≤ n ∧ n ≤ ⌈r⌉) : Rounded r n := by
  have := Int.ceil_le_floor_add_one r
  unfold Rounded
  omega

/-- x.comb.flows.rounding.solution. All entries can be rounded so that the row sums, the column sums
and the total of the new table are rounded values of the old ones. -/
theorem certificate (a : Fin p → Fin q → ℝ) :
    ∃ b : Fin p → Fin q → ℤ, (∀ i j, Rounded (a i j) (b i j)) ∧
      (∀ i, Rounded (∑ j, a i j) (∑ j, b i j)) ∧ (∀ j, Rounded (∑ i, a i j) (∑ i, b i j)) ∧
      Rounded (∑ i, ∑ j, a i j) (∑ i, ∑ j, b i j) := by
  have circ : Circ (real fun x y => ⌊table a x y⌋) (real fun x y => ⌈table a x y⌉) (table a) :=
    ⟨fun x y => ⟨Int.floor_le _, Int.le_ceil _⟩, table_net a⟩
  obtain ⟨g, hg⟩ := integral ⟨_, circ⟩
  have r : ∀ x y, Rounded (table a x y) (g x y) := fun x y => rounded (by
    have := hg.1 x y
    unfold real at this
    exact_mod_cast this)
  have z : ∀ x y, table a x y = 0 → g x y = 0 := fun x y e => by
    simpa [Rounded, e] using r x y
  have bal : ∀ x, net g x = 0 := fun x => by
    have := hg.2 x
    rw [Arche.Lessons.Matchings.Flow.castNet] at this
    exact_mod_cast this
  have row : ∀ i, ∑ j, g (.inl (.inl i)) (.inl (.inr j)) = g (.inr true) (.inl (.inl i)) := by
    intro i
    have e := bal (.inl (.inl i))
    simp only [net, sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_bool] at e
    simp only [z (.inl (.inl _)) (.inl (.inl _)) rfl, z (.inl (.inl _)) (.inr _) rfl,
      z (.inl (.inr _)) (.inl (.inl _)) rfl, z (.inr false) (.inl _) rfl, sum_const_zero] at e
    linarith
  have col : ∀ j, ∑ i, g (.inl (.inl i)) (.inl (.inr j)) = g (.inl (.inr j)) (.inr false) := by
    intro j
    have e := bal (.inl (.inr j))
    simp only [net, sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_bool] at e
    simp only [z (.inl (.inr _)) (.inl _) rfl, z (.inl (.inr _)) (.inr true) rfl,
      z (.inr true) (.inl (.inr _)) rfl, z (.inr false) (.inl _) rfl, sum_const_zero] at e
    linarith
  have total : ∑ i, g (.inr true) (.inl (.inl i)) = g (.inr false) (.inr true) := by
    have e := bal (.inr true)
    simp only [net, sum_sub_distrib, Fintype.sum_sum_type, Fintype.sum_bool] at e
    simp only [z (.inr true) (.inl (.inr _)) rfl, z (.inr true) (.inr _) rfl,
      z (.inl (.inl _)) (.inr true) rfl, z (.inl (.inr _)) (.inr true) rfl, sum_const_zero] at e
    linarith
  refine ⟨fun i j => g (.inl (.inl i)) (.inl (.inr j)), fun i j => r _ _, fun i => ?_, fun j => ?_,
    ?_⟩
  · rw [row]
    exact r (.inr true) (.inl (.inl i))
  · rw [col]
    exact r (.inl (.inr j)) (.inr false)
  · simp_rw [row]
    rw [total]
    exact r (.inr false) (.inr true)

end Arche.Lessons.NetworkFlows.Rounding
