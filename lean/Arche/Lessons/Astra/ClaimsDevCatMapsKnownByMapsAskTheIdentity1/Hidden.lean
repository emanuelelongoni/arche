import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Counts
import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Pairs
import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Cyclic
import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Quat
import Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Presentation
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Hidden

open Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Shared
open Counts

lemma changeTarget {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (X : Type*) [Group X] : Nat.card (X →* G) = Nat.card (X →* H) := by
  apply Nat.card_congr
  exact {
    toFun := fun f => e.toMonoidHom.comp f
    invFun := fun f => e.symm.toMonoidHom.comp f
    left_inv := fun f => by ext x; simp
    right_inv := fun f => by ext x; simp }

lemma test {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    {a b c d : ℕ} (g : Data G a b) (h : Data H c d)
    (X : Type*) [Group X] [IsCyclic X] :
    Nat.card (X →* G) = Nat.card (X →* H) :=
  Cyclic.same G H g.1 h.1 (g.2.1.trans h.2.1.symm) (g.2.2.1.trans h.2.2.1.symm)

lemma numbers {G : Type} [Group G] {a b : ℕ} (h : Data G a b) :
    Nat.card (P →* G) = a ∧ Nat.card (QuaternionGroup 2 →* G) = b :=
  ⟨(Pairs.count G h.1).trans h.2.2.2.1,(Quat.count G).trans h.2.2.2.2⟩

def Result (G : Type) [Group G] : Prop :=
  (∀ (X : Type*) [Group X] [IsCyclic X],
    Nat.card (X →* P) = Nat.card (X →* G) ∧ Nat.card (X →* G) = Nat.card (X →* R)) ∧
  (Nat.card (P →* P) = 256 ∧ Nat.card (P →* G) = 160 ∧ Nat.card (P →* R) = 160) ∧
  (Nat.card (QuaternionGroup 2 →* P) = 16 ∧ Nat.card (QuaternionGroup 2 →* G) = 16 ∧
    Nat.card (QuaternionGroup 2 →* R) = 112) ∧
  IsEmpty (P ≃* G) ∧ IsEmpty (P ≃* R) ∧ IsEmpty (G ≃* R)

lemma result {G : Type} [Group G] (e : Q ≃* G) : Result G := by
  obtain ⟨p₁,p₂⟩ := numbers dataP
  obtain ⟨q₁,q₂⟩ := numbers dataQ
  obtain ⟨r₁,r₂⟩ := numbers dataR
  rw [changeTarget e P] at q₁
  rw [changeTarget e (QuaternionGroup 2)] at q₂
  refine ⟨fun X _ _ => ?_,⟨p₁,q₁,r₁⟩,⟨p₂,q₂,r₂⟩,⟨fun i => ?_⟩,⟨fun i => ?_⟩,⟨fun i => ?_⟩⟩
  · rw [← changeTarget e X]
    exact ⟨test dataP dataQ X, test dataQ dataR X⟩
  · rw [changeTarget i P,q₁] at p₁
    contradiction
  · rw [changeTarget i P,r₁] at p₁
    contradiction
  · rw [changeTarget i (QuaternionGroup 2),r₂] at q₂
    contradiction

theorem certificate :
    (Nat.card Q = 16 ∧ r^4 = 1 ∧ s^4 = 1 ∧ s*r*s⁻¹ = r⁻¹ ∧
      Subgroup.closure ({r,s} : Set Q) = ⊤) ∧
    Result Q ∧
    ∀ (G : Type) [Group G] (a b : G), Nat.card G = 16 →
      a^4 = 1 → b^4 = 1 → b*a*b⁻¹ = a⁻¹ →
      Subgroup.closure ({a,b} : Set G) = ⊤ → Result G := by
  refine ⟨presentation,result (MulEquiv.refl Q),?_⟩
  intro G _ a b n ha hb c gen
  obtain ⟨e⟩ := Presentation.unique G a b n ha hb c gen
  exact result e

end Arche.Lessons.Astra.ClaimsDevCatMapsKnownByMapsAskTheIdentity1.Hidden
