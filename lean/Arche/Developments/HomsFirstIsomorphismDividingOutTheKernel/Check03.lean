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

def six : R →+ R where
  toFun x := 6*x
  map_zero' := by simp
  map_add' := mul_add 6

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

theorem certificate (N : Subgroup S) [N.Normal] (v : (N : Set S) = ↑V)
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

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check03
