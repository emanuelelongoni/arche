import Mathlib
import Arche.Lessons.PGroups.PCentre
import Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms

namespace Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Prime
open Subgroup Arche.Lessons.PGroups.PCentre
open Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms

variable (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
    (h : IsPGroup p G) (N : Subgroup G) [hN : N.Normal] (hc : Nat.card N = p)

include hp h hN hc

theorem intersection : N ≤ center G := by
  obtain ⟨n,hn⟩ := h.exists_card_eq
  have ne : N ≠ ⊥ := fun e => hp.out.ne_one (hc.symm.trans (card_eq_one.mpr e))
  have hi := (normalFixed hn N ne).2.2
  have d : Nat.card (N ⊓ center G : Subgroup G) ∣ p :=
    (card_dvd_of_le inf_le_left).trans (dvd_of_eq hc)
  have eq := (Nat.dvd_prime hp.out).mp d
  have he := eq.resolve_left (fun e => hi (card_eq_one.mp e))
  exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [hc,he]))

theorem automorphisms : N ≤ center G := by
  have : IsCyclic N := isCyclic_of_prime_card hc
  obtain ⟨_,_,A,⟨e⟩⟩ := (n_over_c N).2.2.1 hN
  have d : (centralizer (N : Set G)).index ∣ p - 1 := by
    have he : (centralizer (N : Set G)).index = Nat.card A := Nat.card_congr e.toEquiv
    rw [he, ← Nat.totient_prime hp.out, ← hc, ← IsCyclic.card_mulAut]
    exact A.card_subgroup_dvd_card
  obtain ⟨n,hn⟩ := h.exists_card_eq
  have c : p.Coprime (p - 1) := hp.out.coprime_iff_not_dvd.mpr (by
    have := hp.out.one_lt
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
    omega)
  have hi : (centralizer (N : Set G)).index = 1 :=
    Nat.eq_one_of_dvd_coprimes (c.pow_left n)
      ((index_dvd_card _).trans (dvd_of_eq hn)) d
  exact centralizer_eq_top_iff_subset.mp (index_eq_one.mp hi)

end Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Prime
