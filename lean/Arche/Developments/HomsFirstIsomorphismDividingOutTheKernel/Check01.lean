import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check01

abbrev S := Equiv.Perm (Fin 3)
abbrev sign : S →* ℤˣ := Equiv.Perm.sign

lemma sign_size : Nat.card sign.range = 2 := by
  rw [← Subgroup.index_ker]
  exact alternatingGroup.index_eq_two

lemma six : Nat.card S = 6 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

abbrev R := ZMod 12
def four : R →+ R where
  toFun x := 4*x
  map_zero' := by simp
  map_add' := mul_add 4

abbrev C := Multiplicative (ZMod 2)
def embed : C →* S where
  toFun x := if x = 1 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' := by decide

theorem certificate :
    (Nat.card four.ker = 4 ∧ four.ker.index = 3 ∧ Nat.card four.range = 3) ∧
    (Nat.card sign.ker = 3 ∧ sign.ker.index = 2 ∧ Nat.card sign.range = 2) ∧
    (Nat.card embed.ker = 1 ∧ embed.ker.index = 2 ∧ Nat.card embed.range = 2) := by
  have k : Nat.card four.ker = 4 := by
    change Nat.card {x : R // 4*x = 0} = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have a := AddSubgroup.card_ker_mul_card_range four
  rw [k, show Nat.card R = 12 by rw [Nat.card_eq_fintype_card, ZMod.card]] at a
  have b := Subgroup.card_ker_mul_card_range sign
  rw [six, sign_size] at b
  have e : embed.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr (by
    intro x y
    exact (by decide : ∀ x y : C, embed x = embed y → x = y) x y)
  have c := Subgroup.card_ker_mul_card_range embed
  have t : Nat.card C = 2 := by
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [e, Subgroup.card_bot, one_mul, t] at c
  rw [AddSubgroup.index_ker, Subgroup.index_ker, Subgroup.index_ker]
  exact ⟨⟨k,by omega,by omega⟩,⟨by omega,sign_size,sign_size⟩,
    ⟨by rw [e, Subgroup.card_bot],c,c⟩⟩

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check01
