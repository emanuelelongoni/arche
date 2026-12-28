import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Orbit counting and the count of the colourings that one element fixes, in the form in which the
proofs on colourings use them. -/

namespace Arche.Lessons.Catalogue.Actions.SharedA03

open MulAction Function

/-- Orbit counting: the numbers of fixed points add up to the number of orbits times `|G|`. -/
theorem orbit_counting (G X : Type*) [Group G] [Fintype G] [Finite X] [MulAction G X] :
    ∑ g : G, Nat.card (fixedBy X g) = Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Nat.card_eq_fintype_card]
  convert h

/-- The colourings that a permutation leaves alone are the colourings of its cycles. -/
def invariant {P K : Type*} (π : Equiv.Perm P) :
    {h : P → K // ∀ x, h (π x) = h x} ≃ (Quotient (Equiv.Perm.SameCycle.setoid π) → K) where
  toFun h := fun q => Quotient.liftOn q h.1 (by
    have step (n : ℕ) (x : P) : h.1 ((π ^ n) x) = h.1 x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h.2, ih]
    rintro x _ ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact (step n x).symm
    · have := step n ((π ^ (-(n : ℤ))) x)
      rw [← this, ← Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, mul_inv_cancel]
      rfl)
  invFun c := ⟨fun x => c (Quotient.mk _ x), fun x =>
    congrArg c (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π x)))⟩
  left_inv _ := rfl
  right_inv c := funext fun q => Quotient.inductionOn q fun _ => rfl

/-- A permutation with `c` cycles fixes `k ^ c` colourings in `k` colours. -/
theorem card_invariant {P K : Type*} [Finite P] (π : Equiv.Perm P) :
    Nat.card {h : P → K // ∀ x, h (π x) = h x} =
      Nat.card K ^ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) := by
  rw [Nat.card_congr (invariant π), Nat.card_fun]

end Arche.Lessons.Catalogue.Actions.SharedA03
