import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# A normal subgroup whose order and index are coprime

One statement with two proofs. The first bounds the order of a coset in the quotient, the second the
order of the image of a subgroup.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.CoprimeOrderAndIndex

open Subgroup

/-- The theorem on a normal subgroup `H` of a finite group with `gcd(|H|, [G : H]) = 1`. -/
def CoprimeOrderIndexClaim {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  (H : Set G) = {g : G | g ^ Nat.card H = 1} ∧
  (∀ K : Subgroup G, Nat.card K ∣ Nat.card H → K ≤ H) ∧
  (∀ K : Subgroup G, Nat.card K = Nat.card H ↔ K = H) ∧
  H.Characteristic

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup inside `H` with as many elements as `H` is `H`. -/
private theorem unique_of_le {H : Subgroup G}
    (h2 : ∀ K : Subgroup G, Nat.card K ∣ Nat.card H → K ≤ H) (K : Subgroup G) :
    Nat.card K = Nat.card H ↔ K = H :=
  ⟨fun h => eq_of_le_of_card_ge (h2 K h.dvd) h.ge, fun h => by rw [h]⟩

omit [Finite G] in
/-- `f(H)` has the order of `H`, so it is `H`. -/
private theorem characteristic_of_unique {H : Subgroup G}
    (h : ∀ K : Subgroup G, Nat.card K = Nat.card H ↔ K = H) : H.Characteristic :=
  characteristic_iff_map_eq.mpr fun f =>
    (h _).mp (Nat.card_congr (H.equivMapOfInjective f.toMonoidHom f.injective).toEquiv).symm

omit [Finite G] in
private theorem pow_card {H : Subgroup G} {h : G} (hh : h ∈ H) : h ^ Nat.card H = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard H hh)

/-- Atom `grp.homs.normal-hall-characteristic.proof-order-in-the-quotient`. If `g ^ m = 1`, the order
of the coset `gH` divides `m` and `[G : H]`, so it is `1`. Parts 2 and 3 follow from part 1. -/
theorem by_order_of_a_coset (H : Subgroup G) [H.Normal]
    (hco : (Nat.card H).gcd H.index = 1) : CoprimeOrderIndexClaim H := by
  have h1 : ∀ g : G, g ^ Nat.card H = 1 → g ∈ H := by
    intro g hg
    have hm : orderOf (g : G ⧸ H) ∣ Nat.card H := by
      rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, hg, QuotientGroup.mk_one]
    have hn : orderOf (g : G ⧸ H) ∣ H.index := orderOf_dvd_natCard _
    have hone : orderOf (g : G ⧸ H) = 1 := Nat.eq_one_of_dvd_coprimes hco hm hn
    exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hone)
  have h2 : ∀ K : Subgroup G, Nat.card K ∣ Nat.card H → K ≤ H := fun K hK k hk =>
    h1 k (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard K hk).trans hK))
  exact ⟨Set.ext fun g => ⟨pow_card, h1 g⟩, h2, unique_of_le h2,
    characteristic_of_unique (unique_of_le h2)⟩

/-- Atom `grp.homs.normal-hall-characteristic.proof-image-in-the-quotient`. For a subgroup `K` whose
order divides `m`, the order of `KH/H ≅ K/(K ∩ H)` divides `m` and `[G : H]`, so `KH = H`. Part 1 is
then the case of a cyclic subgroup. -/
theorem by_image_of_a_subgroup (H : Subgroup G) [H.Normal]
    (hco : (Nat.card H).gcd H.index = 1) : CoprimeOrderIndexClaim H := by
  have h2 : ∀ K : Subgroup G, Nat.card K ∣ Nat.card H → K ≤ H := by
    intro K hK
    -- the second isomorphism theorem
    have hiso : Nat.card (K ⧸ H.subgroupOf K) =
        Nat.card (↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H)) :=
      Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient K H).toEquiv
    have hm : Nat.card (↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H)) ∣ Nat.card H :=
      hiso ▸ (index_dvd_card (H.subgroupOf K)).trans hK
    have hn : Nat.card (↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H)) ∣ H.index :=
      Dvd.intro _ (relIndex_mul_index (le_sup_right : H ≤ K ⊔ H))
    have hone : H.relIndex (K ⊔ H) = 1 := Nat.eq_one_of_dvd_coprimes hco hm hn
    exact le_sup_left.trans (relIndex_eq_one.mp hone)
  refine ⟨Set.ext fun g => ⟨pow_card, fun hg => ?_⟩, h2, unique_of_le h2,
    characteristic_of_unique (unique_of_le h2)⟩
  refine h2 (zpowers g) ?_ (mem_zpowers g)
  rw [Nat.card_zpowers]
  exact orderOf_dvd_iff_pow_eq_one.mpr hg

end Arche.Lessons.GroupProofs.Homomorphisms.CoprimeOrderAndIndex
