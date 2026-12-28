import Arche.Lessons.CertFour.AbFinite.Shared
import Arche.Lessons.CertFour.AbFinite.MaximalOrder

set_option autoImplicit false

namespace Arche.Lessons.CertFour.AbFinite.PowerOfExponent

open Subgroup Monoid Shared

universe u

/-- First paragraph: each `|g i|` divides `m`, so the product of the orders divides `m ^ n`. -/
theorem generated {G : Type u} [CommGroup G] {n : ℕ} (g : Fin n → G)
    (gen : closure (Set.range g) = ⊤) {m : ℕ} (hm : 0 < m) (h : ∀ i, g i ^ m = 1) :
    Finite G ∧ Nat.card G ∣ m ^ n := by
  have ord (i : Fin n) : orderOf (g i) ∣ m := orderOf_dvd_of_pow_eq_one (h i)
  obtain ⟨F, d⟩ := card_dvd_prod_orderOf g
    (fun i => (Nat.pos_of_dvd_of_pos (ord i) hm).ne') gen
  refine ⟨F, d.trans ?_⟩
  have := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ (fun _ => m) fun i _ => ord i
  simpa using this

/-- The first paragraph applied to the list of all elements: if `k` kills a finite abelian group,
its order divides a power of `k`. -/
theorem card_dvd_pow {G : Type u} [CommGroup G] [Finite G] {k : ℕ} (hk : 0 < k)
    (h : ∀ g : G, g ^ k = 1) : ∃ s : ℕ, Nat.card G ∣ k ^ s := by
  refine ⟨Nat.card G, (generated (fun i => (Finite.equivFin G).symm i) ?_ hk fun i => h _).2⟩
  rw [(Finite.equivFin G).symm.surjective.range_eq, Subgroup.closure_univ]

/-- grp.abelian.order-divides-power-of-exponent.proof-orders-divide-m. -/
theorem order_divides_power (G : Type u) [CommGroup G] {n : ℕ} (g : Fin n → G)
    (gen : closure (Set.range g) = ⊤) :
    (∀ m : ℕ, 0 < m → (∀ i, g i ^ m = 1) → Finite G ∧ Nat.card G ∣ m ^ n) ∧
    (Finite G → exponent G ∣ Nat.card G ∧ Nat.card G ∣ exponent G ^ n ∧
      ∀ p : ℕ, p.Prime → (p ∣ Nat.card G ↔ p ∣ exponent G)) := by
  refine ⟨fun m hm h => generated g gen hm h, fun F => ?_⟩
  obtain ⟨ex, d⟩ := MaximalOrder.statement_three (G := G)
  have up := (generated g gen ex.exponent_pos fun i => pow_exponent_eq_one (g i)).2
  exact ⟨d, up, fun p hp => ⟨fun h => hp.dvd_of_dvd_pow (h.trans up), fun h => h.trans d⟩⟩

end Arche.Lessons.CertFour.AbFinite.PowerOfExponent
