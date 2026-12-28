import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Actions

open MulAction
open scoped Pointwise Classical

variable (G : Type*) [Group G] [Fintype G]

theorem subsets_of_four (hG : Fintype.card G = 12) :
    (Finset.univ (α := G) |>.powersetCard 4).card = 495 ∧
    ∀ S : Finset G, S.card = 4 → Odd (Nat.card (orbit G S)) →
      Nat.card (stabilizer G S) = 4 ∧ Nat.card (orbit G S) = 3 := by
  constructor
  · rw [Finset.card_powersetCard, Finset.card_univ, hG]
    decide
  intro S hs ho
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let embed : stabilizer G S → S := fun g => ⟨g.val * x, by
    have mem : g.val • x ∈ g.val • S := Finset.smul_mem_smul_finset hx
    rw [mem_stabilizer_iff.mp g.property] at mem
    exact mem⟩
  have inj : Function.Injective embed := by
    intro g k eq
    exact Subtype.ext (mul_right_cancel (show g.val * x = k.val * x from congrArg Subtype.val eq))
  have small := Nat.card_le_card_of_injective embed inj
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hs] at small
  have prod : Nat.card (orbit G S) * Nat.card (stabilizer G S) = 12 := by
    let := Fintype.ofFinite (orbit G S)
    let := Fintype.ofFinite (stabilizer G S)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      card_orbit_mul_card_stabilizer_eq_card_group, hG]
  obtain ⟨n, hn⟩ := ho
  generalize Nat.card (stabilizer G S) = m at *
  interval_cases m <;> omega

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Actions
