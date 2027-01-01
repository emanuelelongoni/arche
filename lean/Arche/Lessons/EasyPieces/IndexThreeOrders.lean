import Mathlib

/-! Certificate of `x.tech.use-the-smallest-prime-divisor.01.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.IndexThreeOrders

abbrev S3 := Equiv.Perm (Fin 3)

abbrev H6 : Subgroup S3 := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

abbrev C2 := Multiplicative (ZMod 2)

abbrev S4 := Equiv.Perm (Fin 4)

abbrev G48 := S4 × C2

def rot4 : S4 := finRotate 4

def ref4 : S4 := Equiv.swap (0 : Fin 4) 2

def D4 : Subgroup S4 := Subgroup.closure {rot4, ref4}

abbrev H48 : Subgroup G48 := D4.prod ⊤

/-! ## Smallest prime factor lemmas -/

private lemma minFac_eq_three {n : ℕ} (hn : 3 ∣ n) (h2 : ¬ 2 ∣ n) :
    Nat.minFac n = 3 := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at hn
  have hle : Nat.minFac n ≤ 3 := Nat.minFac_le_of_dvd (by norm_num) hn
  have hp : 2 ≤ Nat.minFac n := (Nat.minFac_prime hn1).two_le
  have h23 : Nat.minFac n = 2 ∨ Nat.minFac n = 3 := by omega
  rcases h23 with h | h
  · exact absurd (h ▸ Nat.minFac_dvd n) h2
  · exact h

private lemma minFac_27 : Nat.minFac 27 = 3 :=
  minFac_eq_three (by norm_num) (by norm_num)

private lemma minFac_33 : Nat.minFac 33 = 3 :=
  minFac_eq_three (by norm_num) (by norm_num)

private lemma minFac_75 : Nat.minFac 75 = 3 :=
  minFac_eq_three (by norm_num) (by norm_num)

private lemma minFac_6 : Nat.minFac 6 = 2 := by
  rw [Nat.minFac_eq_two_iff]
  norm_num

private lemma minFac_48 : Nat.minFac 48 = 2 := by
  rw [Nat.minFac_eq_two_iff]
  norm_num

private lemma normal_of_index_three {G : Type*} [Group G] {n : ℕ}
    (hcard : Nat.card G = n) (hmin : Nat.minFac n = 3)
    {H : Subgroup G} (hindex : H.index = 3) : H.Normal := by
  apply Subgroup.normal_of_index_eq_minFac_card
  rw [hindex, hcard, hmin]

private lemma normal_index_three_27 :
    ∀ (G : Type*) [Group G], Nat.card G = 27 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal := by
  intro G _ hG H hH
  exact normal_of_index_three hG minFac_27 hH

private lemma normal_index_three_33 :
    ∀ (G : Type*) [Group G], Nat.card G = 33 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal := by
  intro G _ hG H hH
  exact normal_of_index_three hG minFac_33 hH

private lemma normal_index_three_75 :
    ∀ (G : Type*) [Group G], Nat.card G = 75 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal := by
  intro G _ hG H hH
  exact normal_of_index_three hG minFac_75 hH

/-! ## The witness in `S₃` for order `6` -/

private lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  norm_num

private lemma swap01_sq : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by
  ext i
  fin_cases i <;> simp [pow_two]

private lemma orderOf_swap01 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact orderOf_eq_prime (p := 2) swap01_sq (by decide)

private lemma card_H6 : Nat.card H6 = 2 := by
  rw [H6, Nat.card_zpowers, orderOf_swap01]

private lemma index_H6 : H6.index = 3 := by
  have h := H6.index_mul_card
  rw [card_H6, card_S3] at h
  omega

private lemma mem_H6_iff (x : S3) :
    x ∈ H6 ↔ x = 1 ∨ x = Equiv.swap (0 : Fin 3) 1 := by
  rw [H6, mem_zpowers_iff_mem_range_orderOf, orderOf_swap01]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hkx⟩
    rw [← hkx]
    interval_cases k
    · left
      simp
    · right
      simp
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩

private lemma swap12_not_mem_H6 : Equiv.swap (1 : Fin 3) 2 ∉ H6 := by
  intro h
  rw [mem_H6_iff] at h
  rcases h with h | h
  · exact (by decide : Equiv.swap (1 : Fin 3) 2 ≠ 1) h
  · exact (by decide : Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (0 : Fin 3) 1) h

private lemma conj_S3 :
    Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        Equiv.swap (0 : Fin 3) 2 = Equiv.swap (1 : Fin 3) 2 := by
  decide

private lemma H6_not_normal : ¬ H6.Normal := by
  intro hN
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ H6 := Subgroup.mem_zpowers _
  have hconj := hN.conj_mem (Equiv.swap (0 : Fin 3) 1) hmem
    (Equiv.swap (0 : Fin 3) 2)
  have heq : Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
      (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap (1 : Fin 3) 2 := by
    decide
  rw [heq] at hconj
  exact swap12_not_mem_H6 hconj

/-! ## The witness in `S₄ × C₂` for order `48` -/

private lemma card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  norm_num

private lemma card_C2 : Nat.card C2 = 2 := by
  rw [Nat.card_eq_fintype_card]
  simp

private lemma card_G48 : Nat.card G48 = 48 := by
  rw [G48, Nat.card_prod, card_S4, card_C2]

private def d4List : List S4 :=
  [1, rot4, rot4 ^ 2, rot4 ^ 3, ref4, rot4 * ref4, rot4 ^ 2 * ref4,
    rot4 ^ 3 * ref4]

private def d4Finset : Finset S4 := d4List.toFinset

private def D4explicit : Subgroup S4 where
  carrier := (d4Finset : Set S4)
  one_mem' := by
    change (1 : S4) ∈ d4Finset
    decide
  mul_mem' := by
    intro x y hx hy
    change x * y ∈ d4Finset at ⊢
    have hx' : x ∈ d4List := by simpa [d4Finset] using hx
    have hy' : y ∈ d4List := by simpa [d4Finset] using hy
    simp only [d4List, List.mem_cons, List.mem_nil_iff, or_false] at hx' hy'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ d4Finset at ⊢
    have hx' : x ∈ d4List := by simpa [d4Finset] using hx
    simp only [d4List, List.mem_cons, List.mem_nil_iff, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma d4Finset_card : d4Finset.card = 8 := by decide

private lemma D4_eq_D4explicit : D4 = D4explicit := by
  apply le_antisymm
  · rw [D4, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change rot4 ∈ d4Finset
      decide
    · change ref4 ∈ d4Finset
      decide
  · intro x hx
    have hx' : x ∈ d4List := by simpa [D4explicit, d4Finset] using hx
    simp only [d4List, List.mem_cons, List.mem_nil_iff, or_false] at hx'
    have hrot : rot4 ∈ D4 := Subgroup.subset_closure (by simp)
    have href : ref4 ∈ D4 := Subgroup.subset_closure (by simp)
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact D4.one_mem
    · exact hrot
    · exact D4.pow_mem hrot 2
    · exact D4.pow_mem hrot 3
    · exact href
    · exact D4.mul_mem hrot href
    · exact D4.mul_mem (D4.pow_mem hrot 2) href
    · exact D4.mul_mem (D4.pow_mem hrot 3) href

private def d4Equiv : D4explicit ≃ {x : S4 // x ∈ d4Finset} where
  toFun x := ⟨x.1, by simpa [D4explicit] using x.2⟩
  invFun x := ⟨x.1, by simpa [D4explicit] using x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_D4 : Nat.card D4 = 8 := by
  rw [D4_eq_D4explicit, Nat.card_congr d4Equiv, Nat.card_eq_fintype_card]
  have hfc : Fintype.card {x : S4 // x ∈ d4Finset} = d4Finset.card := by
    simpa using Fintype.card_coe d4Finset
  rw [hfc, d4Finset_card]

private lemma card_H48 : Nat.card H48 = 16 := by
  rw [H48]
  have h1 : Nat.card (D4.prod (⊤ : Subgroup C2)) =
      Nat.card D4 * Nat.card (⊤ : Subgroup C2) := by
    rw [Nat.card_congr (Subgroup.prodEquiv D4 (⊤ : Subgroup C2)).toEquiv,
      Nat.card_prod]
  rw [h1, card_D4, Subgroup.card_top, card_C2]

private lemma index_H48 : H48.index = 3 := by
  have h := H48.index_mul_card
  rw [card_H48, card_G48] at h
  omega

private lemma ref4_mem_D4 : ref4 ∈ D4 := Subgroup.subset_closure (by simp)

private lemma swap12_not_mem_D4 : Equiv.swap (1 : Fin 4) 2 ∉ D4 := by
  intro h
  have h2 : Equiv.swap (1 : Fin 4) 2 ∈ D4explicit := by
    rw [← D4_eq_D4explicit]
    exact h
  have h' : Equiv.swap (1 : Fin 4) 2 ∈ d4Finset := by
    simpa [D4explicit] using h2
  exact (by decide : Equiv.swap (1 : Fin 4) 2 ∉ d4Finset) h'

private lemma conj_G48 :
    (Equiv.swap (0 : Fin 4) 1, (1 : C2)) * (ref4, (1 : C2)) *
        (Equiv.swap (0 : Fin 4) 1, (1 : C2))⁻¹ =
      (Equiv.swap (1 : Fin 4) 2, (1 : C2)) := by
  decide

private lemma H48_not_normal : ¬ H48.Normal := by
  intro hN
  have hmem : (ref4, (1 : C2)) ∈ H48 := by
    rw [H48, Subgroup.mem_prod]
    exact ⟨ref4_mem_D4, trivial⟩
  have hconj := hN.conj_mem (ref4, (1 : C2)) hmem
    (Equiv.swap (0 : Fin 4) 1, (1 : C2))
  rw [conj_G48] at hconj
  rw [H48, Subgroup.mem_prod] at hconj
  exact swap12_not_mem_D4 hconj.1

theorem main :
    (∀ (G : Type*) [Group G], Nat.card G = 27 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 33 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 75 →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    Nat.minFac 27 = 3 ∧ Nat.minFac 33 = 3 ∧ Nat.minFac 75 = 3 ∧
    Nat.minFac 6 = 2 ∧ Nat.minFac 48 = 2 ∧
    Nat.card S3 = 6 ∧
    Nat.card H6 = 2 ∧
    H6.index = 3 ∧
    (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        Equiv.swap (0 : Fin 3) 2 = Equiv.swap (1 : Fin 3) 2) ∧
    Equiv.swap (1 : Fin 3) 2 ∉ H6 ∧
    ¬ H6.Normal ∧
    Nat.card S4 = 24 ∧
    Nat.card C2 = 2 ∧
    Nat.card G48 = 48 ∧
    Nat.card D4 = 8 ∧
    Nat.card H48 = 16 ∧
    H48.index = 3 ∧
    (ref4 ∈ D4) ∧
    ((Equiv.swap (0 : Fin 4) 1, (1 : C2)) * (ref4, (1 : C2)) *
        (Equiv.swap (0 : Fin 4) 1, (1 : C2))⁻¹ =
        (Equiv.swap (1 : Fin 4) 2, (1 : C2))) ∧
    (Equiv.swap (1 : Fin 4) 2 ∉ D4) ∧
    ¬ H48.Normal := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact normal_index_three_27
  · exact normal_index_three_33
  · exact normal_index_three_75
  · exact minFac_27
  · exact minFac_33
  · exact minFac_75
  · exact minFac_6
  · exact minFac_48
  · exact card_S3
  · exact card_H6
  · exact index_H6
  · exact conj_S3
  · exact swap12_not_mem_H6
  · exact H6_not_normal
  · exact card_S4
  · exact card_C2
  · exact card_G48
  · exact card_D4
  · exact card_H48
  · exact index_H48
  · exact ref4_mem_D4
  · exact conj_G48
  · exact swap12_not_mem_D4
  · exact H48_not_normal

end Arche.Lessons.EasyPieces.IndexThreeOrders
