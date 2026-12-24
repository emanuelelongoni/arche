import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check05

open Equiv.Perm VectorsProdEqOne
variable {G : Type*} [Group G] {n : ℕ} [NeZero n]

abbrev X (G : Type*) [Group G] (n : ℕ) := ↥(vectorsProdEqOne G n)
abbrev C (n : ℕ) := Multiplicative (Fin n)

omit [NeZero n] in
lemma reduce (t : X G n) (k : ℕ) : rotate t (k % n) = rotate t k := by
  apply Subtype.ext
  apply Subtype.ext
  change t.val.val.rotate (k % n) = t.val.val.rotate k
  simpa only [t.val.property] using t.val.val.rotate_mod k

local instance rotation : MulAction (C n) (X G n) where
  smul k t := rotate t k.toAdd.val
  one_smul t := rotate_zero t
  mul_smul i j t := by
    change rotate t (i.toAdd + j.toAdd).val =
      rotate (rotate t j.toAdd.val) i.toAdd.val
    rw [Fin.val_add, reduce, rotate_rotate, Nat.add_comm]

lemma fixed (t : X G n) : t ∈ MulAction.fixedPoints (C n) (X G n) ↔
    ∃ a : G, t.val.val = List.replicate n a ∧ a ^ n = 1 := by
  constructor
  · intro h
    have hr : rotate t 1 = t :=
      (reduce t 1).symm.trans (h (Multiplicative.ofAdd ⟨1 % n, Nat.mod_lt _ (NeZero.pos n)⟩))
    obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp
      (Subtype.ext_iff.mp (Subtype.ext_iff.mp hr))
    rw [t.val.property] at ha
    refine ⟨a, ha, ?_⟩
    rw [← List.prod_replicate, ← ha]
    exact t.property
  · rintro ⟨a, ha, _⟩ k
    apply Subtype.ext
    apply Subtype.ext
    change t.val.val.rotate k.toAdd.val = t.val.val
    rw [ha, List.rotate_replicate]

open MulAction

-- Every nonidentity element generates the group, so its fixed set is the common one.
lemma countOrbits (H Y : Type*) [Group H] [Fintype H] [Fintype Y] [MulAction H Y]
    (p : ℕ) [Fact p.Prime] (hp : Nat.card H = p) :
    Nat.card (orbitRel.Quotient H Y) * p =
      (p - 1) * Nat.card (fixedPoints H Y) + Nat.card Y := by
  classical
  let _ := Fintype.ofFinite (orbitRel.Quotient H Y)
  have gen (g : H) (hg : g ≠ 1) : fixedBy Y g = fixedPoints H Y := by
    ext y
    constructor
    · intro hy k
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp
        (mem_zpowers_of_prime_card (g' := k) hp hg)
      exact mem_fixedBy_zpow hy j
    · exact fun h => h g
  have hc : Fintype.card H = p := Nat.card_eq_fintype_card.symm.trans hp
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group H Y
  simp only [← Nat.card_eq_fintype_card] at hb
  rw [hp, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : H))] at hb
  rw [← hb, fixedBy_one_eq_univ]
  congr 1
  · rw [Finset.sum_congr (s₂ := Finset.univ.erase (1 : H)) (g := fun _ => Nat.card (fixedPoints H Y))
      rfl (fun g hg => by rw [gen g (Finset.mem_erase.mp hg).1]), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc, smul_eq_mul]
  · simp

abbrev A := ↥(alternatingGroup (Fin 4))
abbrev R (p : ℕ) := {a : A // a ^ p = 1}

lemma column (p : ℕ) [Fact p.Prime] :
    Nat.card (X A p) = Fintype.card A ^ (p-1) ∧
    Nat.card (fixedPoints (C p) (X A p)) = Nat.card (R p) ∧
    Nat.card (orbitRel.Quotient (C p) (X A p)) * p =
      (p-1) * Nat.card (R p) + Fintype.card A ^ (p-1) := by
  have size : Nat.card (X A p) = Fintype.card A ^ (p-1) :=
    Nat.card_eq_fintype_card.trans (VectorsProdEqOne.card A p)
  let f : R p → fixedPoints (C p) (X A p) := fun a =>
    ⟨⟨List.Vector.replicate p a.val, (List.prod_replicate p a.val).trans a.property⟩,
      (fixed _).mpr ⟨a.val, rfl, a.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (List.replicate_right_injective (NeZero.ne p)
        (congrArg (fun t : ↥(fixedPoints (C p) (X A p)) => t.val.val.val) h))
    · intro t
      obtain ⟨a, ha, h⟩ := (fixed t.val).mp t.property
      exact ⟨⟨a, h⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩
  have he := (Nat.card_congr (Equiv.ofBijective f hf)).symm
  refine ⟨size, he, ?_⟩
  rw [countOrbits (C p) (X A p) p (show Nat.card (Fin p) = p from Nat.card_fin p), he, size]

set_option maxHeartbeats 1500000 in
theorem certificate :
    Fintype.card A = 12 ∧ Nat.card (R 2) = 4 ∧ Nat.card (R 3) = 9 ∧
    Nat.card (X A 2) = 12 ∧ Nat.card (X A 3) = 144 ∧
    Nat.card (fixedPoints (C 2) (X A 2)) = 4 ∧ Nat.card (fixedPoints (C 3) (X A 3)) = 9 ∧
    Nat.card (orbitRel.Quotient (C 2) (X A 2)) = 8 ∧
    Nat.card (orbitRel.Quotient (C 3) (X A 3)) = 54 := by
  have a : Fintype.card A = 12 := by decide +kernel
  have b : Nat.card (R 2) = 4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have c : Nat.card (R 3) = 9 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h := column 2
  have k := column 3
  rw [a, b] at h
  rw [a, c] at k
  omega

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check05
