import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Paradoxes
open Finset Arche.Lessons.FiniteChance.Space

abbrev Toss := Bool × Bool
def coin := uniform Toss
def parity (w : Toss) := xor w.1 w.2
def joint (X Y : Toss → Bool) := ∀ a b,
  P coin (fun w => X w = a ∧ Y w = b) =
    P coin (fun w => X w = a) * P coin (fun w => Y w = b)

/-- prob.finite.false-pairwise.witness, by enumeration of the four tosses. -/
theorem xorWitness :
    joint Prod.fst Prod.snd ∧ joint Prod.fst parity ∧ joint Prod.snd parity ∧
    P coin (fun w => w.1 = true ∧ w.2 = true ∧ parity w = true) = 0 ∧
    P coin (fun w => w.1 = true) * P coin (fun w => w.2 = true) *
      P coin (fun w => parity w = true) = 1/8 := by
  have pairs : joint Prod.fst Prod.snd ∧ joint Prod.fst parity ∧ joint Prod.snd parity := by
    refine ⟨?_,?_,?_⟩ <;> intro a b <;> cases a <;> cases b <;>
      norm_num [coin,P,E,uniform,Fintype.sum_prod_type,Fintype.sum_bool,parity]
  refine ⟨pairs.1,pairs.2.1,pairs.2.2,?_⟩
  norm_num [coin,P,E,uniform,Fintype.sum_prod_type,Fintype.sum_bool,parity]

/-- prob.finite.false-simpson.witness, comparing exact rates before and after pooling. -/
theorem reversal :
    (234:ℝ)/270 < 81/87 ∧ (55:ℝ)/80 < 192/263 ∧
    ((81:ℝ)+192)/(87+263) = 273/350 ∧
    ((234:ℝ)+55)/(270+80) = 289/350 ∧ (273:ℝ)/350 < 289/350 ∧
    (87:ℝ)/350*(81/87)+263/350*(192/263) = 273/350 ∧
    (270:ℝ)/350*(234/270)+80/350*(55/80) = 289/350 := by
  norm_num

/-- prob.finite.false-simpson.witness, the common-weights qualification. -/
theorem equalShares {a b c d t : ℝ} (h : b < a) (k : d < c) (l : 0 ≤ t) (u : t ≤ 1) :
    t*b + (1-t)*d < t*a + (1-t)*c := by
  rcases l.eq_or_lt with e|e
  · subst t
    simpa
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h e)
    (mul_le_mul_of_nonneg_left k.le (sub_nonneg.mpr u))
end Arche.Lessons.FiniteChance.Paradoxes
