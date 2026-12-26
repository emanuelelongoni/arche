import Mathlib


namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Orders

open Subgroup

theorem certificate {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hc : (Nat.card N).Coprime N.index) :
    (N : Set G) = {g | g ^ Nat.card N = 1} ∧
    (∀ g : G, g ∈ N ↔ orderOf g ∣ Nat.card N) ∧
    (∀ K : Subgroup G, Nat.card K ∣ Nat.card N → K ≤ N) ∧
    (∀ K : Subgroup G, Nat.card K = Nat.card N → K = N) ∧ N.Characteristic := by
  have inside (K : Subgroup G) (g : G) (hg : g ∈ K) : orderOf g ∣ Nat.card K := by
    rw [orderOf_dvd_iff_pow_eq_one]
    simpa only [map_pow, map_one, Subgroup.subtype_apply] using congrArg K.subtype (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard (⟨g,hg⟩ : K)))
  have test (g : G) : g ∈ N ↔ orderOf g ∣ Nat.card N := by
    refine ⟨inside N g, fun h => ?_⟩
    let π := QuotientGroup.mk' N
    have e : orderOf (π g) = 1 := Nat.eq_one_of_dvd_coprimes hc
      (dvd_trans (orderOf_map_dvd π g) h) (orderOf_dvd_natCard (π g))
    exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp e)
  have incl (K : Subgroup G) (h : Nat.card K ∣ Nat.card N) : K ≤ N :=
    fun g hg => (test g).mpr ((inside K g hg).trans h)
  have unique (K : Subgroup G) (h : Nat.card K = Nat.card N) : K = N :=
    eq_of_le_of_card_ge (incl K (dvd_of_eq h)) h.ge
  refine ⟨Set.ext (fun g => (test g).trans orderOf_dvd_iff_pow_eq_one), test, incl, unique,
    characteristic_iff_map_eq.mpr (fun f => unique _ ?_)⟩
  exact card_map_of_injective f.injective

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Orders
