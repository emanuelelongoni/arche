import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Lessons.Actions.RotationOfTuplesWithProductE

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

-- Rotate the forced first entry of Mathlib's vectorEquiv to the end.
def turn (G : Type*) [Group G] (m : ℕ) : Equiv.Perm (X G (m+1)) where
  toFun t := rotate t 1
  invFun t := rotate t m
  left_inv t := by dsimp; rw [rotate_rotate, Nat.add_comm 1 m, rotate_length]
  right_inv t := by dsimp; rw [rotate_rotate, rotate_length]

def complete (G : Type*) [Group G] (m : ℕ) :=
  (vectorEquiv G m).trans (turn G m)

lemma lastEntry (m : ℕ) (u : List.Vector G m) :
    (complete G m u).val.val = u.val ++ [u.val.prod⁻¹] := by
  change (u.val.prod⁻¹ :: u.val).rotate (0+1) = _
  rw [List.rotate_cons_succ, List.rotate_zero]

lemma conjugate (a : G) (l : List G) :
    (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a := by
  simp

def constant (a : {a : G // a ^ n = 1}) :
    ↥(MulAction.fixedPoints (C n) (X G n)) :=
  ⟨⟨List.Vector.replicate n a.val, (List.prod_replicate n a.val).trans a.property⟩,
    (fixed _).mpr ⟨a.val, rfl, a.property⟩⟩

def generator (n : ℕ) [NeZero n] : C n := Multiplicative.ofAdd 1

open Fin.NatCast in
lemma generated (k : C n) : generator n ^ k.toAdd.val = k := by
  unfold generator
  rw [← ofAdd_nsmul, nsmul_one]
  exact congrArg Multiplicative.ofAdd (Fin.ext (Nat.mod_eq_of_lt k.toAdd.isLt))

lemma powers (m : ℕ) (z : ℤ) (t : X G (m+1)) :
    generator (m+1) ^ z • t = (turn G m ^ z) t := by
  let φ := MulAction.toPermHom (C (m+1)) (X G (m+1))
  have hg : φ (generator (m+1)) = turn G m :=
    Equiv.Perm.ext (fun u => reduce u 1)
  change φ (generator (m+1) ^ z) t = _
  rw [map_zpow, hg]

theorem certificate (G : Type*) [Group G] (m : ℕ) :
    (∀ u : List.Vector G m, (complete G m u).val.val = u.val ++ [u.val.prod⁻¹]) ∧
    (∀ [Fintype G], Fintype.card (X G (m+1)) = Fintype.card G ^ m) ∧
    (∀ a : G, ∀ l : List G, (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a) ∧
    (∀ t : X G (m+1), rotate t (m+1) = t ∧ Function.Bijective (turn G m)) ∧
    (∀ k : C (m+1), ∀ t : X G (m+1), k • t = rotate t k.toAdd.val) ∧
    Nat.card (C (m+1)) = m+1 ∧
    (∀ k : C (m+1), generator (m+1) ^ k.toAdd.val = k) ∧
    (∀ z : ℤ, ∀ t : X G (m+1), generator (m+1) ^ z • t = (turn G m ^ z) t) ∧
    Function.Bijective (constant (G := G) (n := m+1)) := by
  refine ⟨lastEntry m, fun [Fintype G] => ?_, conjugate, fun t => ⟨rotate_length t, (turn G m).bijective⟩,
    fun _ _ => rfl, (show Nat.card (Fin (m+1)) = m+1 from Nat.card_fin _),
    generated, powers m, ?_, ?_⟩
  · exact (Fintype.card_congr (complete G m).symm).trans (card_vector m)
  · intro a b h
    exact Subtype.ext (List.replicate_right_injective (Nat.succ_ne_zero m)
      (congrArg (fun t : ↥(MulAction.fixedPoints (C (m+1)) (X G (m+1))) => t.val.val.val) h))
  · intro t
    obtain ⟨a, ha, h⟩ := (fixed t.val).mp t.property
    exact ⟨⟨a, h⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩

#print axioms certificate

end Arche.Lessons.Actions.RotationOfTuplesWithProductE
