import Mathlib

/-! Certificate of `x.grp.abelian.exponent.09.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

set_option maxRecDepth 10000

namespace Arche.Lessons.EasyPieces.CyclicByExponent

lemma perm3_card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm]
  norm_num

lemma perm3_exponent : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have h2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    have hs₂ : s₂.IsSwap := by
      rw [Equiv.Perm.swap_isSwap_iff]
      decide
    have hord₂ : orderOf s₂ = 2 := hs₂.orderOf
    have hd := Monoid.order_dvd_exponent s₂
    rwa [hord₂] at hd
  have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    have hs₃ : Equiv.Perm.IsThreeCycle s₃ := by
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
        (a := (0 : Fin 3)) (b := (1 : Fin 3)) (c := (2 : Fin 3))
        (by decide) (by decide) (by decide)
    have hord₃ : orderOf s₃ = 3 := hs₃.orderOf
    have hd := Monoid.order_dvd_exponent s₃
    rwa [hord₃] at hd
  have hdiv6 : Monoid.exponent (Equiv.Perm (Fin 3)) ∣ 6 := by
    have h := Group.exponent_dvd_nat_card (G := Equiv.Perm (Fin 3))
    rw [perm3_card] at h
    exact h
  have h6div : 6 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
    have h := Nat.lcm_dvd h2 h3
    have hlcm : Nat.lcm 2 3 = 6 := by norm_num [Nat.lcm]
    rwa [hlcm] at h
  exact Nat.dvd_antisymm hdiv6 h6div

lemma perm3_not_cyclic : ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  rw [Equiv.Perm.isCyclic_iff_card_le_two]
  simp

lemma perm3_no_order_six : ∀ g : Equiv.Perm (Fin 3), orderOf g ≠ 6 := by
  intro g hg
  have hcyc : IsCyclic (Equiv.Perm (Fin 3)) := by
    apply isCyclic_of_orderOf_eq_card g
    rw [hg, perm3_card]
  exact perm3_not_cyclic hcyc

lemma perm3_not_comm : ¬ (∀ x y : Equiv.Perm (Fin 3), x * y = y * x) := by
  intro h
  have h' := h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
    decide
  exact hne h'

lemma zpowers_eq_top_of_orderOf_eq_card {G : Type*} [Group G] [Finite G] {a : G}
    (h : orderOf a = Nat.card G) : Subgroup.zpowers a = ⊤ := by
  apply Subgroup.eq_top_of_card_eq (H := Subgroup.zpowers a)
  rw [Nat.card_zpowers, h]

theorem main :
    (∀ (G : Type*) [CommGroup G] [Finite G],
      IsCyclic G ↔ Monoid.exponent G = Nat.card G) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      IsCyclic G → Monoid.exponent G = Nat.card G) ∧
    (∀ (G : Type*) [Group G] (g : G),
      orderOf g ∣ Monoid.exponent G) ∧
    (∀ (G : Type*) [Group G], Monoid.exponent G ∣ Nat.card G) ∧
    (∀ (G : Type*) [Group G] {g : G},
      Subgroup.zpowers g = ⊤ → orderOf g = Nat.card G) ∧
    (∀ (G : Type*) [CommGroup G] [Finite G],
      Monoid.exponent G = Nat.card G →
        ∃ a : G, orderOf a = Nat.card G ∧ Subgroup.zpowers a = ⊤) ∧
    Monoid.exponent (Equiv.Perm (Fin 3)) = 6 ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
    (∀ g : Equiv.Perm (Fin 3), orderOf g ≠ 6) ∧
    ¬ (∀ x y : Equiv.Perm (Fin 3), x * y = y * x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _
    exact IsCyclic.iff_exponent_eq_card
  · intro G _ _ hcyc
    exact IsCyclic.exponent_eq_card
  · intro G _ g
    exact Monoid.order_dvd_exponent g
  · intro G _
    exact Group.exponent_dvd_nat_card
  · intro G _ g hg
    exact orderOf_eq_card_of_zpowers_eq_top hg
  · intro G _ _ h
    have hcyc : IsCyclic G := (IsCyclic.iff_exponent_eq_card).mpr h
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
    have hcard : orderOf a = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers ha
    exact ⟨a, hcard, zpowers_eq_top_of_orderOf_eq_card hcard⟩
  · exact perm3_exponent
  · exact perm3_card
  · exact perm3_not_cyclic
  · exact perm3_no_order_six
  · exact perm3_not_comm

end Arche.Lessons.EasyPieces.CyclicByExponent