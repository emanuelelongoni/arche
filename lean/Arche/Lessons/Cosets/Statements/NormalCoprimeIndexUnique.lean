import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalCoprimeIndexUnique

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.normal-coprime-index-unique. -/
theorem normalCoprimeIndexUnique [Finite G] (N : Subgroup G) [N.Normal]
    (h : (Nat.card N).Coprime N.index) :
    (∀ x : G, x ∈ N ↔ x ^ Nat.card N = 1) ∧
      (∀ H : Subgroup G, Nat.card H = Nat.card N → H = N) := by
  have characterize (x : G) : x ∈ N ↔ x ^ Nat.card N = 1 := by
    constructor
    · intro hx
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : N)))
    · intro hx
      let q := QuotientGroup.mk' N
      have powQ : q x ^ Nat.card N = 1 := by rw [← map_pow, hx, map_one]
      have d₁ := orderOf_dvd_iff_pow_eq_one.mpr powQ
      have d₂ : orderOf (q x) ∣ N.index := orderOf_dvd_natCard _
      have d : orderOf (q x) ∣ 1 := h.gcd_eq_one ▸ Nat.dvd_gcd d₁ d₂
      exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp d))
  refine ⟨characterize, fun H size => eq_of_le_of_card_ge (fun x hx => ?_) size.ge⟩
  exact (characterize x).mpr (size ▸ congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H))))

end Arche.Lessons.Cosets.Statements.NormalCoprimeIndexUnique
