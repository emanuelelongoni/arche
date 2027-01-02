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

theorem upper {G : Type*} [Group G] [Group.IsNilpotent G] (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : N ⊓ Subgroup.center G ≠ ⊥ := by
  classical
  have occurs : ∃ j : ℕ, N ⊓ upperCentralSeries G j ≠ ⊥ :=
    ⟨Group.nilpotencyClass G,by rw [upperCentralSeries_nilpotencyClass,inf_top_eq]; exact hN⟩
  let i := Nat.find occurs
  have hi : N ⊓ upperCentralSeries G i ≠ ⊥ := Nat.find_spec occurs
  have pos : i ≠ 0 := by
    intro h
    exact hi (by rw [h,upperCentralSeries_zero,inf_bot_eq])
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have prev : N ⊓ upperCentralSeries G j = ⊥ :=
    not_not.mp (Nat.find_min occurs (show j < i by omega))
  have le : N ⊓ upperCentralSeries G i ≤ N ⊓ center G := by
    rw [hj]
    rintro x ⟨hx,hz⟩
    refine ⟨hx,mem_center_iff.mpr fun g => ?_⟩
    have hc : ⁅x,g⁆ ∈ N ⊓ upperCentralSeries G j :=
      ⟨commutator_le_left N ⊤ (commutator_mem_commutator hx (mem_top g)),
        mem_upperCentralSeries_succ_iff.mp hz g⟩
    rw [prev,mem_bot,commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc.symm
  have first : i = 1 := by
    have one : N ⊓ upperCentralSeries G 1 ≠ ⊥ := by
      rw [upperCentralSeries_one]
      exact fun h => hi (le_bot_iff.mp (le.trans h.le))
    have bound : i ≤ 1 := Nat.find_min' occurs one
    omega
  rwa [first,upperCentralSeries_one] at hi

theorem firstUpper (G : Type*) [Group G] [Group.IsNilpotent G] : Claim G :=
  consequences fun N _ => upper N

end Arche.Lessons.Astra.NilpotentNilpotentGroups1.Centre
