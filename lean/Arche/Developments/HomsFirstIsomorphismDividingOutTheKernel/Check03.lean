import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check03

open Equiv
abbrev S := Perm (Fin 4)
abbrev sign : S →* ℤˣ := Perm.sign
abbrev R := ZMod 12

def V : Finset S :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

def fourGroup : Subgroup S where
  carrier := {x | x ∈ V}
  one_mem' := by decide
  mul_mem' := by
    have h : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V := by decide
    exact fun {a b} ha hb => h a ha b hb
  inv_mem' := by
    have h : ∀ a ∈ V, a⁻¹ ∈ V := by decide
    exact fun {a} ha => h a ha

instance : fourGroup.Normal where
  conj_mem := by
    have h : ∀ a ∈ V, ∀ g : S, g * a * g⁻¹ ∈ V := by decide
    exact h

lemma four_le : fourGroup ≤ sign.ker := by
  have h : ∀ a ∈ V, Perm.sign a = 1 := by decide
  exact fun a ha => h a ha

def six : R →+ R where
  toFun x := 6*x
  map_zero' := by simp
  map_add' := mul_add 6

def multiples : AddSubgroup R where
  carrier := {x | x ∈ ({0,4,8} : Finset R)}
  zero_mem' := by decide
  add_mem' := by
    have h : ∀ a ∈ ({0,4,8} : Finset R), ∀ b ∈ ({0,4,8} : Finset R),
      a + b ∈ ({0,4,8} : Finset R) := by decide
    exact fun {a b} ha hb => h a ha b hb
  neg_mem' := by
    have h : ∀ a ∈ ({0,4,8} : Finset R), -a ∈ ({0,4,8} : Finset R) := by decide
    exact fun {a} ha => h a ha

lemma multiples_le : multiples ≤ six.ker := by
  have h : ∀ a ∈ ({0,4,8} : Finset R), 6 * a = 0 := by decide
  exact fun a ha => h a ha

@[to_additive counts_add]
lemma counts {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N : Subgroup G) [N.Normal] (h : N ≤ f.ker) (n k : ℕ)
    (total : Nat.card G = n * Nat.card N) (pos : 0 < Nat.card N)
    (im : Nat.card f.range = 2) (nk : n = k*2) :
    let g := QuotientGroup.lift N f h
    Nat.card (G ⧸ N) = n ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = k := by
  let g := QuotientGroup.lift N f h
  have q : Nat.card (G ⧸ N) = n := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N] at total
    exact Nat.eq_of_mul_eq_mul_right pos total
  have e : g.range = f.range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
  have c := Subgroup.card_ker_mul_card_range g
  rw [e, im, q] at c
  exact ⟨q, e.symm ▸ im, show Nat.card g.ker = k by omega⟩

private theorem sizes (N : Subgroup S) [N.Normal] (v : (N : Set S) = ↑V)
    (h : N ≤ sign.ker) (M : AddSubgroup R) (m : (M : Set R) = ↑({0,4,8} : Finset R))
    (l : M ≤ six.ker) :
    (let g := QuotientGroup.lift N sign h
     Nat.card (S ⧸ N) = 6 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 3) ∧
    (let g := QuotientGroup.lift sign.ker sign le_rfl
     Nat.card (S ⧸ sign.ker) = 2 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 1) ∧
    (let g := QuotientAddGroup.lift M six l
     Nat.card (R ⧸ M) = 4 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 2) := by
  have a : Nat.card S = 24 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have b : Nat.card N = 4 := by
    change Nat.card ↥(N : Set S) = 4
    rw [v]
    change Nat.card ↥V = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have c : Nat.card M = 3 := by
    change Nat.card ↥(M : Set R) = 3
    rw [m]
    change Nat.card ↥({0,4,8} : Finset R) = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  have d : Nat.card sign.range = 2 := by
    rw [← Subgroup.index_ker]
    exact alternatingGroup.index_eq_two
  have e := Subgroup.card_ker_mul_card_range sign
  rw [d,a] at e
  have r : Nat.card R = 12 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have z : Nat.card six.ker = 6 := by
    change Nat.card {x : R // 6*x = 0} = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have t := AddSubgroup.card_ker_mul_card_range six
  rw [z,r] at t
  exact ⟨counts sign N h 6 3 (by omega) (by omega) d rfl,
    counts sign sign.ker le_rfl 2 1 (by omega) (by omega) d rfl,
    counts_add six M l 4 2 (by omega) (by omega) (by omega) rfl⟩

theorem certificate :
    (∀ x, x ∈ fourGroup ↔ x ∈ V) ∧
    (let g := QuotientGroup.lift fourGroup sign four_le
     Nat.card (S ⧸ fourGroup) = 6 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 3) ∧
    (let g := QuotientGroup.lift sign.ker sign le_rfl
     Nat.card (S ⧸ sign.ker) = 2 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 1) ∧
    (∀ x, x ∈ multiples ↔ x ∈ ({0,4,8} : Finset R)) ∧
    (let g := QuotientAddGroup.lift multiples six multiples_le
     Nat.card (R ⧸ multiples) = 4 ∧ Nat.card g.range = 2 ∧ Nat.card g.ker = 2) := by
  obtain ⟨p, q, r⟩ := sizes fourGroup rfl four_le multiples rfl multiples_le
  exact ⟨fun _ => Iff.rfl, p, q, fun _ => Iff.rfl, r⟩

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check03
