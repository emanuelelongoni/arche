import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check08

abbrev S := Equiv.Perm (Fin 3)
abbrev sign : S →* ℤˣ := Equiv.Perm.sign

lemma sign_size : Nat.card sign.range = 2 := by
  rw [← Subgroup.index_ker]
  exact alternatingGroup.index_eq_two

lemma six : Nat.card S = 6 := by
  rw [Nat.card_perm, Nat.card_fin]
  rfl

theorem certificate :
    Nat.card (1 : S →* S).range = 1 ∧ Nat.card sign.range = 2 ∧
    Nat.card (MonoidHom.id S).range = 6 ∧
    ∀ {H : Type*} [Group H] (f : S →* H), Nat.card f.range ≠ 3 := by
  refine ⟨by simp, sign_size, by simpa using six, ?_⟩
  intro H _ f h
  have count := Subgroup.card_ker_mul_card_range f
  rw [six, h] at count
  obtain ⟨x,hx,unique⟩ := (Nat.card_eq_two_iff' (1 : f.ker)).mp (by omega)
  have nx : (x : S) ≠ 1 := fun e => hx (Subtype.ext e)
  have moves : ∀ a : S, a ≠ 1 → ∃ b : S, b*a*b⁻¹ ≠ a := by decide
  obtain ⟨b,hb⟩ := moves x nx
  let y : f.ker := ⟨_, f.normal_ker.conj_mem x x.property b⟩
  have ny : y ≠ 1 := by
    intro e
    have eq : b*(x : S)*b⁻¹ = 1 := congrArg Subtype.val e
    exact nx (mul_left_cancel (a := b) (by simpa using (mul_inv_eq_one.mp eq)))
  exact hb (congrArg Subtype.val (unique y ny))

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check08
