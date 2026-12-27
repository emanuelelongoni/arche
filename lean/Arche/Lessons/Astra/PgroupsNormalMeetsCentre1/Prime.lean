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

end Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Prime
