import Arche.Lessons.Astra.AbelianInvariantFactors1.Shared
import Arche.Lessons.Astra.AbelianInvariantFactors1.Partitions
namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Number
open Arche.Lessons.CertFour.AbFinite.CountGroups
open Arche.Lessons.CertFour.AbFinite.InvariantFactors
open Partitions
noncomputable section

abbrev Chains (n : ℕ) := {a : Σ r : ℕ, Fin r → ℕ //
  (∀ i, 1 < a.2 i) ∧ (∀ i j, i ≤ j → a.2 i ∣ a.2 j) ∧ (∏ i, a.2 i) = n}

def model {n : ℕ} (a : Chains n) : AbOfOrder n where
  carrier := ∀ i, C (a.val.2 i)
  card := (Shared.total _ (MulEquiv.refl _)).trans a.property.2.2

theorem divisorChains (n : ℕ) (hn : n ≠ 0) : numberOfClasses n = Nat.card (Chains n) := by
  let f : Chains n → Quotient (classes n) := fun c => Quotient.mk _ (model c)
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      obtain ⟨e⟩ : Nonempty ((model a).carrier ≃* (model b).carrier) := Quotient.exact h
      exact Subtype.ext (Peel.unique a.val.2 b.val.2 a.property.1 a.property.2.1
        b.property.1 b.property.2.1 e)
    · intro x
      obtain ⟨G,rfl⟩ := Quotient.exists_rep x
      have : Finite G.carrier := Nat.finite_of_card_ne_zero (G.card.symm ▸ hn)
      obtain ⟨r,d,hd,dd,⟨e⟩⟩ := exists_chain G.carrier
      exact ⟨⟨⟨r,d⟩,hd,dd,(Shared.total d e).symm.trans G.card⟩,
        Quotient.sound (show Nonempty ((∀ i, C (d i)) ≃* G.carrier) from ⟨e.symm⟩)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

theorem certificate :
    (type_of% (@small)) ∧ (type_of% (@count)) ∧ (type_of% (@divisorChains)) ∧
    (type_of% (@primePower)) ∧ (type_of% (@coprime)) :=
  ⟨small,@count,@divisorChains,@primePower,@coprime⟩
end
end Arche.Lessons.Astra.AbelianInvariantFactors1.Number
