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

abbrev Pairs := {p : G × G // p.1 * p.2 = 1}

def turn (p : Pairs G) : Pairs G := ⟨p.val.swap, mul_eq_one_comm.mp p.property⟩

def pairEquiv : Pairs G ≃ G where
  toFun p := p.val.1
  invFun x := ⟨(x, x⁻¹), mul_inv_cancel _⟩
  left_inv p := Subtype.ext (Prod.ext rfl (inv_eq_of_mul_eq_one_right p.property))
  right_inv _ := rfl

def fixedEquiv : Function.fixedPoints (turn G) ≃ {x : G // x = 1 ∨ orderOf x = 2} where
  toFun p := ⟨p.val.val.1, by
    by_cases h : p.val.val.1 = 1
    · exact .inl h
    have e : p.val.val.2 = p.val.val.1 :=
      congrArg (fun q : Pairs G => q.val.1) p.property
    exact .inr (orderOf_eq_prime (by rw [sq]; simpa only [e] using p.val.property) h)⟩
  invFun x := ⟨⟨(x.val, x.val), by
    change x.val * x.val = 1
    rcases x.property with h | h
    · simp [h]
    · rw [← sq]
      exact (orderOf_eq_prime_iff.mp h).1⟩, rfl⟩
  left_inv p := by
    have e : p.val.val.2 = p.val.val.1 :=
      congrArg (fun q : Pairs G => q.val.1) p.property
    exact Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))
  right_inv _ := rfl

theorem odd_number (hG : Even (Fintype.card G)) :
    Fintype.card (Pairs G) = Fintype.card G ∧
    Even (Fintype.card (Function.fixedPoints (turn G))) ∧
    Fintype.card (Function.fixedPoints (turn G)) =
      1 + Fintype.card {x : G // orderOf x = 2} ∧
    Odd (Fintype.card {x : G // orderOf x = 2}) := by
  have hp := Fintype.card_congr (pairEquiv G)
  have ht : (turn G)^[2^1] = id := by funext p; rfl
  have hm := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) ht
  have hc := Fintype.card_congr (fixedEquiv G)
  have hd : Disjoint (fun x : G => x = 1) (fun x => orderOf x = 2) := by
    intro r hr hs x hx
    have h : x = 1 := hr x hx
    have e : orderOf x = 2 := hs x hx
    simp [h] at e
  rw [Fintype.card_subtype_or_disjoint _ _ hd, Fintype.card_subtype_eq] at hc
  rw [Nat.ModEq, hp] at hm
  rw [Nat.even_iff] at hG
  refine ⟨hp, Nat.even_iff.mpr (hm.symm.trans hG), hc, ?_⟩
  rw [Nat.odd_iff]
  omega

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy1.Actions
