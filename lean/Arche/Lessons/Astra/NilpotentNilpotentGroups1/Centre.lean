import Mathlib

namespace Arche.Lessons.Astra.NilpotentNilpotentGroups1.Centre
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- Index zero here represents N₁ in the text. -/
def down (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | i+1 => ⁅down N i, ⊤⁆

lemma bounds (N : Subgroup G) [N.Normal] (i : ℕ) :
    down N i ≤ N ∧ down N i ≤ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => exact ⟨le_rfl,le_top⟩
  | succ i ih =>
    rw [down,lowerCentralSeries_succ]
    exact ⟨(commutator_mono_left ih.1).trans (commutator_le_left _ _),commutator_mono_left ih.2⟩

theorem lower [Group.IsNilpotent G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    N ⊓ center G ≠ ⊥ := by
  classical
  have endAt : ∃ i, down N i = ⊥ :=
    ⟨Group.nilpotencyClass G,bot_unique ((bounds N _).2.trans (le_of_eq lowerCentralSeries_nilpotencyClass))⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find endAt ≠ 0 by
    intro e
    exact hN (show down N 0 = ⊥ by rw [← e]; exact Nat.find_spec endAt))
  have ne : down N i ≠ ⊥ := Nat.find_min endAt (by omega)
  have hc := Nat.find_spec endAt
  rw [hi,down,commutator_eq_bot_iff_le_centralizer,coe_top,centralizer_univ] at hc
  exact fun h => ne (bot_unique ((le_inf (bounds N i).1 hc).trans h.le))

def Claim (G : Type*) [Group G] : Prop :=
  (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ center G ≠ ⊥) ∧
  (Nontrivial G → center G ≠ ⊥) ∧
  (∀ N : Subgroup G, N.Normal → Nat.Prime (Nat.card N) → N ≤ center G)

lemma consequences (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ center G ≠ ⊥) :
    Claim G := by
  refine ⟨h,fun hG => ?_,fun N hn hp => ?_⟩
  · simpa using h ⊤ inferInstance top_ne_bot
  · have ne := h N hn (fun e => hp.ne_one (card_eq_one.mpr e))
    have hd := card_dvd_of_le (show N ⊓ center G ≤ N from inf_le_left)
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (fun e => ne (card_eq_one.mp e))
    have : Finite N := Nat.finite_of_card_ne_zero hp.ne_zero
    exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left he.ge)

theorem commuteDown (G : Type*) [Group G] [Group.IsNilpotent G] : Claim G :=
  consequences fun N _ => lower N

end Arche.Lessons.Astra.NilpotentNilpotentGroups1.Centre
