import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check04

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

theorem certificate (G : Type*) [Group G] [Fintype G] (p : ℕ) [hp : Fact p.Prime]
    (hd : p ∣ Fintype.card G) :
    let F := MulAction.fixedPoints (C p) (X G p)
    Nat.card (X G p) = Fintype.card G ^ (p-1) ∧ p ∣ Nat.card (X G p) ∧
    Nat.card (C p) = p ∧ (∀ t : X G p, rotate t p = t ∧
      ∀ k : C p, k • t = rotate t k.toAdd.val) ∧
    (∀ t : X G p, t ∈ F ↔ ∃ a : G, t.val.val = List.replicate p a ∧ a ^ p = 1) ∧
    Nat.card F ≡ Nat.card (X G p) [MOD p] ∧ p ∣ Nat.card F ∧ p ≤ Nat.card F ∧
    ∃ a : G, a ≠ 1 ∧ a ^ p = 1 ∧ orderOf a = p := by
  intro F
  have size : Nat.card (X G p) = Fintype.card G ^ (p-1) :=
    Nat.card_eq_fintype_card.trans (VectorsProdEqOne.card G p)
  have div : p ∣ Nat.card (X G p) := by
    rw [size]
    exact hd.trans (dvd_pow (dvd_refl _) (Nat.sub_ne_zero_of_lt hp.out.one_lt))
  have hc : Nat.card (C p) = p :=
    show Nat.card (Fin p) = p from Nat.card_fin p
  have pg : IsPGroup p (C p) := IsPGroup.of_card (n := 1) (hc.trans (pow_one p).symm)
  have hmod : Nat.card F ≡ Nat.card (X G p) [MOD p] :=
    (pg.card_modEq_card_fixedPoints (X G p)).symm
  have hf := Nat.modEq_zero_iff_dvd.mp (hmod.trans div.modEq_zero_nat)
  let e : X G p := ⟨List.Vector.replicate p 1, (List.prod_replicate p 1).trans (one_pow p)⟩
  have he : e ∈ F := (fixed e).mpr ⟨1, rfl, one_pow p⟩
  have : Nonempty F := ⟨⟨e, he⟩⟩
  have bound := Nat.le_of_dvd (Nat.card_pos (α := ↥F)) hf
  refine ⟨size, div, hc, fun t => ⟨rotate_length t, fun _ => rfl⟩, fixed, hmod, hf, bound, ?_⟩
  have : Nontrivial F := Finite.one_lt_card_iff_nontrivial.mp (hp.out.one_lt.trans_le bound)
  obtain ⟨t, ht⟩ := exists_ne (⟨e, he⟩ : F)
  obtain ⟨a, ha, h⟩ := (fixed t.val).mp t.property
  have ne : a ≠ 1 := by
    intro eq
    rw [eq] at ha
    exact ht (Subtype.ext (Subtype.ext (Subtype.ext ha)))
  exact ⟨a, ne, h, orderOf_eq_prime h ne⟩

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check04
