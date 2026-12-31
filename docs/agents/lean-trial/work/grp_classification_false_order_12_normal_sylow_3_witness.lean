import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup alternatingGroup

abbrev A4 := alternatingGroup (Fin 4)

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma card_fin4 : Nat.card (Fin 4) = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_A4 : Nat.card A4 = 12 :=
  card_of_card_eq_four card_fin4

lemma factorization_12_three : (12 : ℕ).factorization 3 = 1 := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by decide
  rw [h12, Nat.factorization_mul_apply_of_coprime (by decide), Nat.factorization_pow]
  simp [Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (n := 2) (p := 3) (by decide)]

lemma card_sylow3 (P : Sylow 3 A4) : Nat.card P = 3 := by
  rw [Sylow.card_eq_multiplicity, card_A4, factorization_12_three]
  decide

lemma index_sylow3 (P : Sylow 3 A4) : P.index = 4 := by
  have := P.card_mul_index
  rw [card_sylow3 P, card_A4] at this
  exact Nat.mul_left_cancel (by decide : 0 < 3) (this.trans (by decide))

lemma n3_dvd_four : Nat.card (Sylow 3 A4) ∣ 4 := by
  obtain ⟨P⟩ := Sylow.nonempty (G := A4) (p := 3)
  have := P.card_dvd_index
  rwa [index_sylow3 P] at this

lemma n3_modEq_one : Nat.card (Sylow 3 A4) ≡ 1 [MOD 3] :=
  card_sylow_modEq_one 3 A4

lemma four_modEq_one : 4 ≡ 1 [MOD 3] := by decide

lemma card_three_cycles :
    #{g : A4 | (g : Perm (Fin 4)).cycleType = {3}} = 8 := by
  rw [AlternatingGroup.card_of_cycleType_singleton (n := 3) (by decide) (by decide)]
  decide

lemma three_cycle_order {g : A4} (h : (g : Perm (Fin 4)).cycleType = {3}) :
    orderOf g = 3 := by
  have : IsThreeCycle (g : Perm (Fin 4)) := h
  rw [← Subgroup.orderOf_coe g, IsThreeCycle.orderOf this]

lemma eight_le_order_three :
    8 ≤ Nat.card {g : A4 // orderOf g = 3} := by
  have hfin : Finite {g : A4 // orderOf g = 3} := inferInstance
  let f : {g : A4 // (g : Perm (Fin 4)).cycleType = {3}} → {g : A4 // orderOf g = 3} :=
    fun ⟨g, hg⟩ => ⟨g, three_cycle_order hg⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
  have hf : Finite {g : A4 // (g : Perm (Fin 4)).cycleType = {3}} := inferInstance
  have : Nat.card {g : A4 // (g : Perm (Fin 4)).cycleType = {3}} = 8 := by
    rw [Nat.card_eq_fintype_card, ← card_three_cycles]
    simp [Fintype.card_coe]
  simpa [this] using Nat.card_le_card_of_injective f hinj

lemma n3_ne_one : Nat.card (Sylow 3 A4) ≠ 1 := by
  intro h
  have : Subsingleton (Sylow 3 A4) := (Nat.card_eq_one_iff_unique.mp h).1
  obtain ⟨P⟩ := Sylow.nonempty (G := A4) (p := 3)
  have hcardP : Nat.card P = 3 := card_sylow3 P
  have hfin : Finite {g : P // (g : A4) ≠ 1} := inferInstance
  have htwo : Nat.card {g : P // (g : A4) ≠ 1} = 2 := by
    have : Nat.card {g : P // g ≠ 1} = Nat.card P - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique,
        Nat.card_eq_fintype_card]
      rfl
    have heq : {g : P // (g : A4) ≠ 1} ≃ {g : P // g ≠ 1} :=
      Equiv.subtypeEquivRight fun g => not_congr (by simp)
    rw [Nat.card_congr heq, this, hcardP]
    decide
  let inc : {g : P // (g : A4) ≠ 1} → {g : A4 // orderOf g = 3} := fun ⟨g, hg⟩ =>
    ⟨g, by
      have : Fact (Nat.Prime 3) := inferInstance
      have hord : orderOf g = 3 := by
        apply orderOf_eq_prime
        · have := pow_card_eq_one' (x := g)
          rwa [hcardP] at this
        · exact Subtype.coe_ne_coe.mpr (by simpa using hg)
      rwa [← Subgroup.orderOf_coe g]⟩
  have hinj : Function.Injective inc := fun _ _ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h))
  have hle := Nat.card_le_card_of_injective inc hinj
  have := eight_le_order_three
  omega

lemma n3_eq_four : Nat.card (Sylow 3 A4) = 4 := by
  have hdvd := n3_dvd_four
  have hmod := n3_modEq_one
  have hne := n3_ne_one
  have hpos : 0 < Nat.card (Sylow 3 A4) := Nat.card_pos
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (by simpa using hdvd) with ⟨k, hk, rfl⟩
  interval_cases k
  · cases hne
  · have : (2 : ℕ) ≡ 1 [MOD 3] := hmod
    cases this
  · rfl

lemma four_subgroups_of_order_three :
    Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4 := by
  let e : Sylow 3 A4 ≃ {H : Subgroup A4 // Nat.card H = 3} :=
    { toFun := fun P => ⟨P, card_sylow3 P⟩
      invFun := fun ⟨H, hH⟩ =>
        Sylow.ofCard H (by rw [hH, card_A4, factorization_12_three])
      left_inv := fun P => Sylow.ext (by simp)
      right_inv := fun ⟨H, hH⟩ => Subtype.ext (by simp) }
  rw [← Nat.card_congr e, n3_eq_four]

lemma no_normal_order_three (H : Subgroup A4) (hN : H.Normal) (h3 : Nat.card H = 3) :
    False := by
  let P : Sylow 3 A4 :=
    Sylow.ofCard H (by rw [h3, card_A4, factorization_12_three])
  have : P.Normal := hN
  have : Unique (Sylow 3 A4) := Sylow.unique_of_normal P this
  have : Nat.card (Sylow 3 A4) = 1 := Nat.card_unique
  exact n3_ne_one this

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    Nat.card G = 12 → ∃ H : Subgroup G, H.Normal ∧ Nat.card H = 3

lemma false_claim_fails : ¬ falseClaim := by
  intro h
  obtain ⟨H, hN, h3⟩ := h A4 card_A4
  exact no_normal_order_three H hN h3

theorem main :
    Nat.card A4 = 12 ∧
    Nat.card (Sylow 3 A4) ∣ 4 ∧
    Nat.card (Sylow 3 A4) ≡ 1 [MOD 3] ∧
    4 ≡ 1 [MOD 3] ∧
    #{g : A4 | (g : Perm (Fin 4)).cycleType = {3}} = 8 ∧
    Nat.card (Sylow 3 A4) = 4 ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 3} = 4 ∧
    (∀ H : Subgroup A4, H.Normal → Nat.card H = 3 → False) ∧
    ¬ falseClaim :=
  ⟨card_A4, n3_dvd_four, n3_modEq_one, four_modEq_one, card_three_cycles,
    n3_eq_four, four_subgroups_of_order_three, no_normal_order_three,
    false_claim_fails⟩

end Trial
