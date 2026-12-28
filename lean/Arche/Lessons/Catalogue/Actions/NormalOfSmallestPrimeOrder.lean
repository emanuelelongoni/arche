import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # A normal subgroup of smallest prime order is central -/

namespace Arche.Lessons.Catalogue.Actions.NormalOfSmallestPrimeOrder

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- A conjugacy class with more than one element has at least `p` elements, when no prime below `p`
divides the order of the group. -/
lemma le_card_class (small : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) {b : G}
    (hb : b ∉ center G) : p ≤ (conjugatesOf b).ncard := by
  rw [← index_centralizer_eq_ncard]
  have ne : (centralizer {b}).index ≠ 1 := by
    rw [Ne, index_eq_one]
    intro h
    refine hb (mem_center_iff.mpr fun g => ?_)
    have : g ∈ centralizer {b} := h ▸ mem_top g
    exact (mem_centralizer_singleton_iff.mp this)
  exact (small _ (Nat.minFac_prime ne) ((Nat.minFac_dvd _).trans (index_dvd_card _))).trans
    (Nat.minFac_le (Nat.pos_of_ne_zero index_ne_zero_of_finite))

/-- Atom: `grp.actions.normal-of-smallest-prime-order-is-central.proof-classes-too-small-to-be-proper`.
Let `p` be the smallest prime dividing the order of the finite group `G`. A normal subgroup of
order `p` lies in the centre: it has no room for a class of `p` elements beside the identity. -/
theorem byClasses (_hp : p.Prime) (_dvd : p ∣ Nat.card G)
    (small : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (N : Subgroup G) [hN : N.Normal] (card : Nat.card N = p) : N ≤ center G := by
  intro b hb
  by_contra hc
  have one : (1 : G) ∉ conjugatesOf b := by
    intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp (show IsConj b 1 from h)
    have : b = 1 := by simpa using hg
    exact hc (this ▸ one_mem _)
  have sub : insert 1 (conjugatesOf b) ⊆ (N : Set G) := by
    refine Set.insert_subset N.one_mem fun x hx => ?_
    obtain ⟨g, rfl⟩ := isConj_iff.mp (show IsConj b x from hx)
    exact hN.conj_mem b hb g
  have h := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem one (Set.toFinite _), ← Nat.card_coe_set_eq (N : Set G)] at h
  have := le_card_class small hc
  change _ ≤ Nat.card N at h
  omega

/-- Atom: `grp.actions.normal-of-smallest-prime-order-is-central.proof-map-to-the-automorphism-group`.
The same theorem: conjugation maps `G` to the automorphism group of `N`, of order `p - 1`, and the
order of the image has no possible prime factor. -/
theorem byAutomorphisms (hp : p.Prime) (_dvd : p ∣ Nat.card G)
    (small : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (N : Subgroup G) [N.Normal] (card : Nat.card N = p) : N ≤ center G := by
  have := Fact.mk hp
  have : IsCyclic N := isCyclic_of_prime_card card
  have aut : Nat.card (MulAut N) = p - 1 := by
    rw [IsCyclic.card_mulAut, card, Nat.totient_prime hp]
  let γ : G →* MulAut N := MulAut.conjNormal
  have image : Nat.card γ.range = 1 := by
    by_contra h
    have q := Nat.minFac_prime h
    have big := small _ q ((Nat.minFac_dvd _).trans (card_range_dvd γ))
    have le := Nat.le_of_dvd (by have := hp.two_le; omega)
      (aut ▸ (Nat.minFac_dvd _).trans (card_subgroup_dvd_card γ.range))
    have := hp.two_le
    omega
  have trivial (g : G) : γ g = 1 := by
    have : γ g ∈ γ.range := ⟨g, rfl⟩
    rwa [card_eq_one.mp image, mem_bot] at this
  intro n hn
  refine mem_center_iff.mpr fun g => ?_
  have h := congrArg (fun a : MulAut N => (a ⟨n, hn⟩ : G)) (trivial g)
  exact mul_inv_eq_iff_eq_mul.mp h

end Arche.Lessons.Catalogue.Actions.NormalOfSmallestPrimeOrder
