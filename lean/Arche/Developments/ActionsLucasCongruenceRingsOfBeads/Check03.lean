import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03

open Equiv Equiv.Perm

variable (n : ℕ) [NeZero n]

/-- A tour of `n` points on a circle: a permutation that is one cycle through all the points, and
sends each point to the next one on the tour. -/
def IsTour (s : Perm (ZMod n)) : Prop := s.IsCycle ∧ ∀ x, s x ≠ x

/-- The turn of the circle by one place. It carries the tour `s` to `turn n * s * (turn n)⁻¹`. -/
def turn : Perm (ZMod n) := Equiv.addRight 1

variable {n}

lemma isTour_iff (s : Perm (ZMod n)) : IsTour n s ↔ s.cycleType = {n} := by
  have full : (∀ x, s x ≠ x) ↔ s.supportFinset.card = n := by
    have e := Finset.card_eq_iff_eq_univ s.supportFinset
    rw [ZMod.card] at e
    rw [e, Finset.eq_univ_iff_forall]
    simp
  constructor
  · rintro ⟨c, h⟩
    rw [c.cycleType, full.mp h]
  · intro h
    refine ⟨card_cycleType_eq_one.mp (by rw [h]; rfl), full.mpr ?_⟩
    rw [← sum_cycleType, h, Multiset.sum_singleton]

lemma tours (hn : 2 ≤ n) : Nat.card {s // IsTour n s} = (n - 1).factorial := by
  simp only [isTour_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_of_cycleType_singleton hn (ZMod.card n).ge, ZMod.card, Nat.choose_self, mul_one]

/-- A tour that the turn leaves alone has equal steps. -/
lemma equal_steps (s : Perm (ZMod n)) :
    turn n * s * (turn n)⁻¹ = s ↔ s = Equiv.addRight (s 0) := by
  rw [mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    have step (x : ZMod n) : s (x + 1) = s x + 1 := (congrArg (fun t => t x) h).symm
    have walk (j : ℕ) : s (j : ZMod n) = j + s 0 := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.cast_succ, step, ih]; ring
    ext x
    have := walk x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [this]; rfl
  · intro h
    rw [h]; ext x
    simp [turn, add_right_comm]

/-- The unchanged tours are counted by the lengths of step that give a tour. -/
noncomputable def byStep : {s // IsTour n s ∧ turn n * s * (turn n)⁻¹ = s} ≃
    {k : ZMod n // IsTour n (Equiv.addRight k)} where
  toFun s := ⟨s.1 0, by rw [← (equal_steps s.1).mp s.2.2]; exact s.2.1⟩
  invFun k := ⟨Equiv.addRight k.1, k.2, (equal_steps _).mpr (by simp)⟩
  left_inv s := Subtype.ext ((equal_steps s.1).mp s.2.2).symm
  right_inv k := Subtype.ext (by simp)

lemma unchanged :
    Nat.card {s // IsTour n s ∧ turn n * s * (turn n)⁻¹ = s} =
    (Finset.univ.filter fun k : ZMod n => (Equiv.addRight k).cycleType = {n}).card := by
  rw [Nat.card_congr byStep]
  simp only [isTour_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- There are 720 tours of seven points on a circle, of which 6 do not change when the circle is
turned by one place, and 120 tours of six points, of which 2 do not change. -/
theorem certificate :
    Nat.card {s // IsTour 7 s} = 720 ∧
    Nat.card {s // IsTour 7 s ∧ turn 7 * s * (turn 7)⁻¹ = s} = 6 ∧
    Nat.card {s // IsTour 6 s} = 120 ∧
    Nat.card {s // IsTour 6 s ∧ turn 6 * s * (turn 6)⁻¹ = s} = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tours (by decide)]; rfl
  · rw [unchanged]; decide +kernel
  · rw [tours (by decide)]; rfl
  · rw [unchanged]; decide +kernel

end Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check03
