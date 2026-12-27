import Arche.Lessons.Astra.ClassificationOrder2.Regular

namespace Arche.Lessons.Astra.ClassificationOrder2.Criteria

universe u

theorem iffCyclic {m : ℕ} (hm : 3 ≤ m) (ho : Odd m) :
    (∀ (G : Type u) [Group G], Nat.card G = 2*m → ∃ a : G, orderOf a = m) ↔
    (∀ (H : Type u) [Group H], Nat.card H = m → IsCyclic H) := by
  constructor
  · intro cover H _ hH
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    let C := Multiplicative (ZMod 2)
    have hG : Nat.card (H × C) = 2*m := by
      rw [Nat.card_prod, hH, mul_comm]
      change Nat.card (ZMod 2) * m = 2*m
      rw [Nat.card_zmod]
    -- The odd-order half of H × C₂ is the image of x ↦ (x,1).
    let i : H →* H × C := MonoidHom.inl H C
    have hi : Function.Injective i := fun _ _ e => congrArg Prod.fst e
    have hcard : Nat.card i.range = m := (Nat.card_range_of_injective hi).trans hH
    obtain ⟨K, _, _, _, mem, uniq, _⟩ := Regular.regular hG ho
    obtain ⟨a, ha⟩ := cover (H × C) hG
    have hmem : a ∈ i.range := by
      rw [uniq i.range hcard, mem, ha]
      exact ho
    obtain ⟨x, rfl⟩ := hmem
    rw [orderOf_injective i hi] at ha
    exact isCyclic_of_orderOf_eq_card x (ha.trans hH.symm)
  · intro cyclic G _ hG
    obtain ⟨K, _, _, hK, _⟩ := Regular.regular hG ho
    have : IsCyclic K := cyclic K hK
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
    exact ⟨K.subtype x, (orderOf_injective K.subtype K.subtype_injective x).trans (hx.trans hK)⟩

end Arche.Lessons.Astra.ClassificationOrder2.Criteria
