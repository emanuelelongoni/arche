import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.OtherNames.Claim3

/-!
Certificate for the claim `m3` of
`dev.grp.permutations.conjugacy-is-cycle-type.other-names`, stated in the problem "What Rejewski
could expect".
-/

variable {X : Type*}

/-- The points of the cycle of `s` through `a`: all points that some power of `s` reaches from `a`.
If `s` leaves `a` in its place, this is `{a}`. -/
def cycleOf (s : Equiv.Perm X) (a : X) : Set X := {x | ∃ j : ℤ, (s ^ j) a = x}

/-- The cycles of `s` with exactly `k` points, each given by the set of its points. For `k = 1`
these are the fixed points. -/
def cyclesOfLength (s : Equiv.Perm X) (k : ℕ) : Set (Set X) :=
  {C | (∃ a, C = cycleOf s a) ∧ C.ncard = k}

/-- `P` carries the cycle of `P Q` through `a` to the cycle of `P Q` through `P a`. -/
theorem image_cycleOf {P Q : Equiv.Perm X} (hP : P * P = 1) (hQ : Q * Q = 1) (a : X) :
    P '' cycleOf (P * Q) a = cycleOf (P * Q) (P a) := by
  have hPi : P⁻¹ = P := inv_eq_of_mul_eq_one_left hP
  have hQi : Q⁻¹ = Q := inv_eq_of_mul_eq_one_left hQ
  have hc : P * (P * Q) * P⁻¹ = (P * Q)⁻¹ := by
    rw [mul_inv_rev, hPi, hQi, ← mul_assoc, hP, one_mul]
  have hj : ∀ (j : ℤ) (y : X), P (((P * Q) ^ j) y) = ((P * Q) ^ (-j)) (P y) := by
    intro j y
    have h : P * (P * Q) ^ j = (P * Q) ^ (-j) * P := by
      rw [zpow_neg, ← inv_zpow, ← hc, conj_zpow]
      group
    exact congrArg (fun f : Equiv.Perm X => f y) h
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨-j, (hj j a).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨((P * Q) ^ (-j)) a, ⟨-j, rfl⟩, by rw [hj, neg_neg]⟩

/-- If `P` and `Q` are their own inverses and move every point, then `P` carries no cycle of `P Q`
to itself. -/
theorem not_mem_cycleOf {P Q : Equiv.Perm X} (hP : P * P = 1) (hQ : Q * Q = 1)
    (fP : ∀ x, P x ≠ x) (fQ : ∀ x, Q x ≠ x) (a : X) : P a ∉ cycleOf (P * Q) a := by
  have hPi : P⁻¹ = P := inv_eq_of_mul_eq_one_left hP
  have hQi : Q⁻¹ = Q := inv_eq_of_mul_eq_one_left hQ
  have hc : P * (P * Q) * P⁻¹ = (P * Q)⁻¹ := by
    rw [mul_inv_rev, hPi, hQi, ← mul_assoc, hP, one_mul]
  rintro ⟨t, ht⟩
  have key : ∀ j : ℤ, P (((P * Q) ^ j) a) = ((P * Q) ^ (t - j)) a := by
    intro j
    have h : P * (P * Q) ^ j = (P * Q) ^ (-j) * P := by
      rw [zpow_neg, ← inv_zpow, ← hc, conj_zpow]
      group
    calc P (((P * Q) ^ j) a) = (P * (P * Q) ^ j) a := rfl
      _ = ((P * Q) ^ (-j)) (((P * Q) ^ t) a) := by rw [h, Equiv.Perm.mul_apply, ht]
      _ = ((P * Q) ^ (t - j)) a := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_eq_sub]
  rcases Int.even_or_odd' t with ⟨j, rfl | rfl⟩
  · apply fP (((P * Q) ^ j) a)
    rw [key, show 2 * j - j = j by ring]
  · apply fQ (((P * Q) ^ j) a)
    have h : Q * (P * Q) ^ j = P * (P * Q) ^ (j + 1) := by
      rw [add_comm, zpow_one_add, ← mul_assoc, ← mul_assoc, hP, one_mul]
    calc Q (((P * Q) ^ j) a) = (Q * (P * Q) ^ j) a := rfl
      _ = P (((P * Q) ^ (j + 1)) a) := by rw [h]; rfl
      _ = ((P * Q) ^ j) a := by rw [key, show 2 * j + 1 - (j + 1) = j by ring]

/-- The certificate. Let `P` and `Q` be permutations of a finite set with `P P = 1` and `Q Q = 1`,
neither of which fixes a point. Then for every `k ≥ 1` the number of cycles of `P Q` with exactly
`k` points is even; for `k = 1` this is the number of fixed points of `P Q`. -/
theorem certificate {X : Type*} [Finite X] (P Q : Equiv.Perm X) (hP : P * P = 1) (hQ : Q * Q = 1)
    (fP : ∀ x, P x ≠ x) (fQ : ∀ x, Q x ≠ x) :
    (∀ k : ℕ, 1 ≤ k → Even (cyclesOfLength (P * Q) k).ncard) ∧
    (cyclesOfLength (P * Q) 1).ncard = {x | (P * Q) x = x}.ncard := by
  classical
  refine ⟨fun k _ => ?_, ?_⟩
  · have hfin : (cyclesOfLength (P * Q) k).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin, ← ZMod.natCast_eq_zero_iff_even, Finset.cast_card]
    refine Finset.sum_involution (fun C _ => P '' C) (fun _ _ => by decide) ?_ ?_ ?_
    · intro C hC _ h
      rw [Set.Finite.mem_toFinset] at hC
      obtain ⟨⟨a, rfl⟩, -⟩ := hC
      apply not_mem_cycleOf hP hQ fP fQ a
      rw [← h]
      exact ⟨a, ⟨0, rfl⟩, rfl⟩
    · intro C hC
      rw [Set.Finite.mem_toFinset] at hC ⊢
      obtain ⟨⟨a, rfl⟩, h⟩ := hC
      exact ⟨⟨P a, image_cycleOf hP hQ a⟩, by rw [Set.ncard_image_of_injective _ P.injective, h]⟩
    · intro C _
      have : ∀ x, P (P x) = x := fun x => congrArg (fun f : Equiv.Perm X => f x) hP
      simp [Set.image_image, this]
  · have e : cyclesOfLength (P * Q) 1 = (fun x => ({x} : Set X)) '' {x | (P * Q) x = x} := by
      ext C
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 h
        have ha : a ∈ cycleOf (P * Q) a := ⟨0, rfl⟩
        have ha' : (P * Q) a ∈ cycleOf (P * Q) a := ⟨1, by rw [zpow_one]⟩
        rw [hb, Set.mem_singleton_iff] at ha ha'
        exact ⟨a, ha'.trans ha.symm, by rw [hb, ha]⟩
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a, ?_⟩, Set.ncard_singleton a⟩
        ext x
        constructor
        · rintro rfl
          exact ⟨0, rfl⟩
        · rintro ⟨j, rfl⟩
          exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha j
    rw [e, Set.ncard_image_of_injective _ Set.singleton_injective]

end Arche.Developments.OtherNames.Claim3
