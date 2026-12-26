import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.CertFour.PermSmall.S4ModV

open scoped commutatorElement
namespace Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal
open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.CertFour.PermSmall.NormalS4
open Arche.Lessons.CertFour.PermSmall.S4ModV (card_quotientA)

abbrev G := Perm (Fin 4)

lemma klein : IsKleinFour V := by
  refine ⟨card_V,Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one ?_) ?_⟩
  · intro x
    apply Subtype.ext
    change x.val ^ 2 = 1
    rcases mem_V.mp x.property with h|h|h|h <;> rw [h] <;> decide
  · let d : V := ⟨d1,by decide⟩
    have h : orderOf d = 2 := orderOf_eq_prime (by decide) (by decide)
    exact h ▸ Monoid.order_dvd_exponent d

lemma bottom : Nonempty (V ⧸ (⊥ : Subgroup V) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have := klein
  obtain ⟨e⟩ : Nonempty (V ≃* Multiplicative (ZMod 2 × ZMod 2)) := IsKleinFour.nonempty_mulEquiv
  exact ⟨QuotientGroup.quotientBot.trans e⟩

lemma middle : Nonempty (A 4 ⧸ VA ≃* Multiplicative (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨mulEquivOfPrimeCardEq card_quotientA (by simp)⟩

lemma last : Nonempty (G ⧸ A 4 ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : Nat.card (G ⧸ A 4) = 2 := by
    have he := (A 4).card_eq_card_quotient_mul_card_subgroup
    rw [card_A4, card_S4] at he
    change 24 = Nat.card (G ⧸ A 4) * 12 at he
    omega
  exact ⟨mulEquivOfPrimeCardEq h (by simp)⟩

lemma derived : commutator G = A 4 := by
  have sub : commutator G ≤ A 4 := Group.Abelianization.commutator_le_ker sign
  have he : ⁅(swap 0 1 : G),(swap 0 2 : G)⁆ = c[0,1,2] := by decide
  have hm : (c[0,1,2] : G) ∈ commutator G :=
    by rw [← he]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hn : (c[0,1,2] : G) ∉ V := by decide +kernel
  rcases sumsS (commutator G) inferInstance with h|h|h|h
  · exact (hn ((show commutator G ≤ V by rw [h]; exact bot_le) hm)).elim
  · exact (hn (h ▸ hm)).elim
  · exact h
  · exact (chainS.2.2.not_ge (h ▸ sub)).elim

theorem certificate :
    (∀ N : Subgroup G, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = A 4 ∨ N = ⊤) ∧
    (⊥ < V ∧ V < A 4 ∧ A 4 < ⊤) ∧
    Nonempty (V ⧸ (⊥ : Subgroup V) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
    Nonempty (A 4 ⧸ VA ≃* Multiplicative (ZMod 3)) ∧
    Nonempty (G ⧸ A 4 ≃* Multiplicative (ZMod 2)) ∧
    commutator G = A 4 :=
  ⟨byClassSizes.1,chainS,bottom,middle,last,derived⟩

end Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal
