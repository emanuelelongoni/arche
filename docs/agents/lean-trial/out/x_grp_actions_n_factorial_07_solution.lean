import Mathlib

namespace Trial

open Equiv Equiv.Perm Subgroup

lemma index_eq_four {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hG : Nat.card G = 108) (hH : Nat.card H = 27) : H.index = 4 := by
  have : Finite H := inferInstance
  rw [index_eq_card_div, hG, hH]

lemma relIndex_core_dvd_three {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hG : Nat.card G = 108) (hH : Nat.card H = 27) :
    H.normalCore.relIndex H ∣ 3 := by
  have hidx : H.index = 4 := index_eq_four H hG hH
  have : H.FiniteIndex := inferInstance
  have hmul := relIndex_mul_index (normalCore_le H)
  have hdvd : H.normalCore.index ∣ H.index.factorial := H.index_normalCore_dvd_factorial_index
  rw [hidx] at hmul hdvd
  have h6 : H.normalCore.relIndex H ∣ 6 := by
    have : H.normalCore.relIndex H * 4 ∣ (4).factorial := by
      rwa [hmul]
    simpa using (Nat.mul_dvd_mul_iff_right (by decide : 0 < 4)).1 this
  have h27 : H.normalCore.relIndex H ∣ 27 := by
    simpa [hH] using (H.normalCore.relIndex_dvd_card (K := H))
  have hgcd : Nat.gcd 6 27 = 3 := by decide
  exact hgcd ▸ Nat.dvd_gcd h6 h27

lemma card_core_nine_or_twentyseven {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hG : Nat.card G = 108) (hH : Nat.card H = 27) :
    Nat.card H.normalCore = 9 ∨ Nat.card H.normalCore = 27 := by
  have hdvd := relIndex_core_dvd_three H hG hH
  have hmul := H.normalCore.relIndex_mul_card (K := H)
  have hinter : H.normalCore ⊓ H = H.normalCore := inf_eq_left.2 (normalCore_le H)
  rw [hinter, hH] at hmul
  rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
  · rw [h, one_mul] at hmul
    exact Or.inr hmul
  · rw [h] at hmul
    left
    have : 3 * Nat.card H.normalCore = 27 := hmul
    omega

lemma exists_normal_nine_or_twentyseven {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hG : Nat.card G = 108) (hH : Nat.card H = 27) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 9 ∨ Nat.card N = 27) :=
  ⟨H.normalCore, inferInstance, card_core_nine_or_twentyseven H hG hH⟩

lemma finite_of_card_108 {G : Type*} [Group G] (hG : Nat.card G = 108) : Finite G :=
  Nat.finite_of_card_ne_zero (by simp [hG])

abbrev C108 := Multiplicative (ZMod 108)

def g27 : C108 := Multiplicative.ofAdd (4 : ZMod 108)

lemma orderOf_g27 : orderOf g27 = 27 := by
  have h : addOrderOf (4 : ZMod 108) = 108 / Nat.gcd 108 4 := ZMod.addOrderOf_coe 4 (by decide)
  change addOrderOf (4 : ZMod 108) = 27
  rw [h]
  decide

def H108 : Subgroup C108 := zpowers g27

lemma card_C108 : Nat.card C108 = 108 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma card_H108 : Nat.card H108 = 27 := by
  unfold H108
  rw [Nat.card_zpowers, orderOf_g27]

lemma card_core_H108 : Nat.card H108.normalCore = 27 := by
  have : H108.Normal := by infer_instance
  rw [normalCore_eq_self, card_H108]

abbrev C9 := Multiplicative (ZMod 9)
abbrev A4G := alternatingGroup (Fin 4)

def cyc : Perm (Fin 4) := c[0, 1, 2]

lemma cyc_apply : cyc 0 = 1 ∧ cyc 1 = 2 ∧ cyc 2 = 0 ∧ cyc 3 = 3 := by decide

lemma isThreeCycle_cyc : IsThreeCycle cyc := by
  rw [← card_supportFinset_eq_three_iff]
  have hs : cyc.supportFinset = {0, 1, 2} := by
    ext i
    simp only [mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> simp [cyc_apply]
  rw [hs]
  decide

lemma cyc_mem_A4 : cyc ∈ A4G := IsThreeCycle.mem_alternatingGroup isThreeCycle_cyc

def p3 : A4G := ⟨cyc, cyc_mem_A4⟩
def P : Subgroup A4G := zpowers p3

lemma orderOf_p3 : orderOf p3 = 3 := by
  rw [orderOf_mk]
  exact isThreeCycle_cyc.orderOf

lemma card_P : Nat.card P = 3 := by
  unfold P
  rw [Nat.card_zpowers, orderOf_p3]

lemma card_C9 : Nat.card C9 = 9 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

lemma card_A4 : Nat.card A4G = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

abbrev G9 := C9 × A4G

def H9 : Subgroup G9 := (⊤ : Subgroup C9).prod P

lemma card_G9 : Nat.card G9 = 108 := by
  rw [Nat.card_prod, card_C9, card_A4]

lemma card_H9 : Nat.card H9 = 27 := by
  unfold H9
  rw [Nat.card_congr ((⊤ : Subgroup C9).prodEquiv P).toEquiv, Nat.card_prod, card_top, card_C9,
    card_P]

def dbl : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

lemma dbl_mem_A4 : dbl ∈ A4G := by
  unfold dbl
  rw [mem_alternatingGroup, Perm.sign_mul, sign_swap (by decide : (0 : Fin 4) ≠ 1),
    sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  decide

def σdbl : A4G := ⟨dbl, dbl_mem_A4⟩

lemma dbl_inv : dbl⁻¹ = dbl := by
  have : dbl * dbl = 1 := by decide
  exact inv_eq_of_mul_eq_one_left this

lemma mem_P_cases {x : A4G} (hx : x ∈ P) : x = 1 ∨ x = p3 ∨ x = p3 ^ 2 := by
  unfold P at hx
  rw [mem_zpowers_iff_mem_range_orderOf, orderOf_p3] at hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  interval_cases k <;> simp

lemma P_apply2 {x : A4G} (hx : x ∈ P) (hfix : (x : Perm (Fin 4)) 2 = 2) : x = 1 := by
  rcases mem_P_cases hx with rfl | rfl | rfl
  · rfl
  · simp [p3, cyc_apply] at hfix
  · simp [p3, pow_two, cyc_apply] at hfix

lemma conj_p3_apply2 : ((MulAut.conj σdbl).toMonoidHom p3 : Perm (Fin 4)) 2 = 2 := by
  simp [MulAut.conj_apply, σdbl, p3, dbl, cyc_apply, Equiv.swap_apply_def, mul_apply]

lemma map_conj_apply2 {x : A4G} (hx : x ∈ P.map (MulAut.conj σdbl).toMonoidHom) :
    (x : Perm (Fin 4)) 2 = 2 := by
  obtain ⟨y, hy, rfl⟩ := hx
  rcases mem_P_cases hy with rfl | rfl | rfl
  · simp [MulAut.conj_apply]
  · exact conj_p3_apply2
  · have h : ((MulAut.conj σdbl).toMonoidHom (p3 ^ 2) : Perm (Fin 4)) =
        dbl * (cyc ^ 2) * dbl := by
      simp [MulAut.conj_apply, σdbl, p3, pow_two, dbl_inv]
    rw [h]
    decide

lemma P_inf_conj : P ⊓ P.map (MulAut.conj σdbl).toMonoidHom = ⊥ := by
  apply eq_bot_iff.2
  intro x hx
  exact mem_bot.mpr (P_apply2 hx.1 (map_conj_apply2 hx.2))

def N0 : Subgroup G9 := (⊤ : Subgroup C9).prod (⊥ : Subgroup A4G)

lemma card_N0 : Nat.card N0 = 9 := by
  unfold N0
  rw [Nat.card_congr ((⊤ : Subgroup C9).prodEquiv (⊥ : Subgroup A4G)).toEquiv, Nat.card_prod,
    card_top, card_C9, card_bot]

lemma N0_le_H9 : N0 ≤ H9 := (prod_mono_right (⊤ : Subgroup C9)) bot_le

instance : N0.Normal := by
  have : N0 = (MonoidHom.snd C9 A4G).ker := by
    unfold N0
    ext x
    simp [mem_prod]
  rw [this]
  infer_instance

lemma N0_le_core : N0 ≤ H9.normalCore := (normal_le_normalCore).2 N0_le_H9

lemma prod_inf_prod {G H : Type*} [Group G] [Group H] (A : Subgroup G) (K L : Subgroup H) :
    A.prod K ⊓ A.prod L = A.prod (K ⊓ L) := by
  ext x
  simp [mem_prod, mem_inf]
  tauto

lemma map_conj_H9 :
    H9.map (MulAut.conj ((1 : C9), σdbl)).toMonoidHom =
      (⊤ : Subgroup C9).prod (P.map (MulAut.conj σdbl).toMonoidHom) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases y with ⟨c, p⟩
    have hy' : c ∈ (⊤ : Subgroup C9) ∧ p ∈ P := by
      simpa [H9, mem_prod] using hy
    refine mem_prod.2 ⟨trivial, ⟨p, hy'.2, ?_⟩⟩
    simp [MulAut.conj_apply]
  · intro hx
    rcases x with ⟨c, p⟩
    obtain ⟨hc, ⟨p', hp', hp⟩⟩ := mem_prod.1 hx
    refine ⟨(c, p'), mem_prod.2 ⟨trivial, hp'⟩, ?_⟩
    simp [MulAut.conj_apply] at hp ⊢
    exact hp

lemma card_core_H9 : Nat.card H9.normalCore = 9 := by
  have h1 : H9.normalCore ≤ H9 := normalCore_le _
  have h2 : H9.normalCore ≤ H9.map (MulAut.conj ((1 : C9), σdbl)).toMonoidHom := by
    rw [normalCore_eq_iInf_map_conj]
    exact iInf_le _ ((1 : C9), σdbl)
  have hprod : H9 ⊓ H9.map (MulAut.conj ((1 : C9), σdbl)).toMonoidHom =
      (⊤ : Subgroup C9).prod (P ⊓ P.map (MulAut.conj σdbl).toMonoidHom) := by
    rw [map_conj_H9]
    unfold H9
    rw [prod_inf_prod]
  have hinf : H9.normalCore ≤ N0 := by
    have hle : H9.normalCore ≤ H9 ⊓ H9.map (MulAut.conj ((1 : C9), σdbl)).toMonoidHom :=
      le_inf h1 h2
    rw [hprod, P_inf_conj] at hle
    exact hle
  have heq : N0 = H9.normalCore := le_antisymm N0_le_core hinf
  rw [← heq, card_N0]

theorem main :
    (∀ {G : Type*} [Group G] (H : Subgroup G),
        Nat.card G = 108 → Nat.card H = 27 →
        H.index = 4 ∧ (H.normalCore.relIndex H ∣ 3) ∧
        (Nat.card H.normalCore = 9 ∨ Nat.card H.normalCore = 27)) ∧
    (Nat.card C108 = 108 ∧ Nat.card H108 = 27 ∧ Nat.card H108.normalCore = 27) ∧
    (Nat.card G9 = 108 ∧ Nat.card H9 = 27 ∧ Nat.card H9.normalCore = 9) ∧
    (∀ {G : Type*} [Group G] (H : Subgroup G),
        Nat.card G = 108 → Nat.card H = 27 →
        ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 9 ∨ Nat.card N = 27)) := by
  refine ⟨?_, ⟨card_C108, card_H108, card_core_H108⟩, ⟨card_G9, card_H9, card_core_H9⟩, ?_⟩
  · intro G _ H hG hH
    have : Finite G := finite_of_card_108 hG
    exact ⟨index_eq_four H hG hH, relIndex_core_dvd_three H hG hH,
      card_core_nine_or_twentyseven H hG hH⟩
  · intro G _ H hG hH
    have : Finite G := finite_of_card_108 hG
    exact exists_normal_nine_or_twentyseven H hG hH

end Trial
