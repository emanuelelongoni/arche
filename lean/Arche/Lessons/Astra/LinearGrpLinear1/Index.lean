import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.LinearGrpLinear1.Index
open Finset

/-- Cancel the order of the smaller subgroup in Lagrange's identity.
Writing the remaining factors with a shift includes the empty product for n = 1. -/
theorem cancel {G : Type*} [Group G] [Finite G] {A H : Subgroup G} (h : A ≤ H)
    {p n : ℕ} (hn : 1 ≤ n)
    (ha : Nat.card A = p^n * (p^n - 1))
    (hh : Nat.card H = p^n * ∏ i ∈ range n, (p^n - p^i)) :
    A.relIndex H = ∏ i ∈ range (n-1), (p^n - p^(i+1)) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card A from Nat.card_pos)
  have lag := A.relIndex_mul_card H
  rw [inf_eq_left.mpr h] at lag
  rw [lag, ha, hh]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [prod_range_succ', pow_zero, Nat.succ_sub_one]
  ac_rfl

theorem lower {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    2 ≤ ∏ i ∈ range (n-1), (p^n - p^(i+1)) := by
  have two := hp.two_le
  have bound : p^2 ≤ p^n := Nat.pow_le_pow_right hp.pos hn
  have first : 2 ≤ p^n - p^(0+1) := by
    rw [pow_one]
    rw [pow_two] at bound
    have := Nat.mul_le_mul_left p two
    omega
  refine first.trans (single_le_prod (s := range (n-1)) (a := 0) (f := fun i => p^n - p^(i+1)) (fun i hi => ?_) (mem_range.mpr (by omega)))
  have hi' := mem_range.mp hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.one_lt (by omega))

end Arche.Lessons.Astra.LinearGrpLinear1.Index
