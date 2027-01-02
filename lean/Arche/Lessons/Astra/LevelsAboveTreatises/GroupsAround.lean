import Arche.Drills.Items.Colourings
import Arche.Drills.Items.NoCopyInside

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsAround
open Arche.Drills.Items.Colourings Arche.Drills.Items.NoCopyInside

/-- The order-two subgroup exists, is unique and admits no complementary subgroup. -/
theorem halfTurn (G : Type*) [Group G] [Finite G] [IsCyclic G] (four : Nat.card G = 4) :
    ∃! N : Subgroup G, Nat.card N = 2 ∧ ∀ H : Subgroup G, ¬N.IsComplement' H := by
  obtain ⟨N, hN⟩ := cyclic_exists_card (G := G) 2 (by rw [four]; decide)
  refine ⟨N, ⟨hN, ?_⟩, fun M hM => cyclic_eq_of_card M N (hM.1.trans hN.symm)⟩
  intro H h
  obtain ⟨hm, hc⟩ := (cyclic_complement_iff N H).mp h
  rw [hN, four] at hm
  rw [hN, show Nat.card H = 2 by omega] at hc
  exact (by decide : ¬Nat.Coprime 2 2) hc

/-- Orbits of colourings of the numbered beads, times the number of rotations. -/
theorem necklaces (n : ℕ) [NeZero n] (C : Type*) [Finite C] :
    n * kinds (Turns n) (fun _ : ZMod n → C => True) =
      ∑ g : Turns n, Nat.card {c : ZMod n → C // ∀ i, c (g.toAdd + i) = c i} := by
  simpa only [Fintype.card_multiplicative, ZMod.card, true_and, Kept] using!
    orbit_count (G := Turns n) (fun _ : ZMod n → C => True) (by simp)

end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsAround
