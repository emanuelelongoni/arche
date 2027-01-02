import Mathlib

/-! Certificate of `grp.classification.eg-order-14`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
open scoped BigOperators

namespace Arche.Lessons.EasyPieces.OrderFourteen

abbrev C14 := Multiplicative (ZMod 14)
abbrev D7 := DihedralGroup 7

lemma squares_mod_seven :
    ((1 : ZMod 7)^2 = 1 ∧ (2 : ZMod 7)^2 = 4 ∧ (3 : ZMod 7)^2 = 2 ∧
     (4 : ZMod 7)^2 = 2 ∧ (5 : ZMod 7)^2 = 4 ∧ (6 : ZMod 7)^2 = 1) := by
  decide

lemma solutions_mod_seven : ∀ t : ZMod 7, t^2 = 1 ↔ t = 1 ∨ t = 6 := by
  decide

lemma six_eq_neg_one : (6 : ZMod 7) = -1 := by
  decide

lemma twist_square_one {G : Type*} [Group G] {a b : G} {j : ℤ}
    (ha : orderOf a = 7) (hb : orderOf b = 2)
    (hconj : b * a * b⁻¹ = a ^ j) :
    (j : ZMod 7) ^ 2 = 1 := by
  have hbpow : b ^ 2 = 1 := by simpa [hb] using pow_orderOf_eq_one b
  have hb2 : b * b = 1 := by simpa [pow_two] using hbpow
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hsq : a ^ (j * j) = a := by
    calc
      a ^ (j * j) = (a ^ j) ^ j := by rw [zpow_mul]
      _ = (b * a * b⁻¹) ^ j := by rw [hconj]
      _ = b * (a ^ j) * b⁻¹ := by rw [conj_zpow]
      _ = b * (b * a * b⁻¹) * b⁻¹ := by rw [hconj]
      _ = (b * b) * a * (b * b) := by
            rw [hb_inv]
            group
      _ = a := by rw [hb2]; simp
  have hdiv : (7 : ℤ) ∣ j * j - 1 := by
    have htmp : (orderOf a : ℤ) ∣ j * j - 1 := by
      rw [orderOf_dvd_sub_iff_zpow_eq_zpow]
      simpa using hsq
    simpa [ha] using htmp
  have hz : ((j * j - 1 : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (j * j - 1) 7).2 hdiv
  push_cast at hz
  linear_combination hz

lemma C14_counts :
    Fintype.card {x : C14 // orderOf x = 2} = 1 ∧
    Fintype.card {x : C14 // orderOf x = 7} = 6 ∧
    Fintype.card {x : C14 // orderOf x = 14} = 6 := by
  have htot : Fintype.card C14 = 14 := by simp [C14]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient (α := C14) (d := 2) (by norm_num [htot])]
    norm_num
  · rw [Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient (α := C14) (d := 7) (by norm_num [htot])]
    decide
  · rw [Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient (α := C14) (d := 14) (by norm_num [htot])]
    decide

lemma orderOf_r_ne_two (i : ZMod 7) : orderOf (DihedralGroup.r i) ≠ 2 := by
  rw [DihedralGroup.orderOf_r]
  have hd : Nat.gcd 7 i.val = 1 ∨ Nat.gcd 7 i.val = 7 := by
    have hdvd : Nat.gcd 7 i.val ∣ 7 := Nat.gcd_dvd_left 7 i.val
    have hp : Nat.Prime 7 := by norm_num
    exact hp.eq_one_or_self_of_dvd (Nat.gcd 7 i.val) hdvd
  rcases hd with hd | hd <;> rw [hd] <;> norm_num

lemma orderOf_r_eq_seven_iff (i : ZMod 7) :
    orderOf (DihedralGroup.r i) = 7 ↔ i ≠ 0 := by
  rw [DihedralGroup.orderOf_r]
  constructor
  · intro h hi
    subst hi
    simp at h
  · intro hi
    have hval : i.val ≠ 0 := by
      rw [ZMod.val_ne_zero]
      exact hi
    have hd : Nat.gcd 7 i.val = 1 ∨ Nat.gcd 7 i.val = 7 := by
      have hdvd : Nat.gcd 7 i.val ∣ 7 := Nat.gcd_dvd_left 7 i.val
      have hp : Nat.Prime 7 := by norm_num
      exact hp.eq_one_or_self_of_dvd (Nat.gcd 7 i.val) hdvd
    rcases hd with hd | hd
    · rw [hd]
    · exfalso
      have h7 : 7 ∣ i.val := by simpa [hd] using Nat.gcd_dvd_right 7 i.val
      have hlt : i.val < 7 := i.val_lt
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt h7 hlt
      exact hval this

lemma D7_counts :
    Fintype.card {x : D7 // orderOf x = 2} = 7 ∧
    Fintype.card {x : D7 // orderOf x = 7} = 6 := by
  constructor
  · let e2 : {x : D7 // orderOf x = 2} ≃ ZMod 7 :=
      { toFun := fun x =>
          match x with
          | ⟨y, h⟩ =>
            match y with
            | DihedralGroup.r i => False.elim (orderOf_r_ne_two i h)
            | DihedralGroup.sr i => i
        invFun := fun i => ⟨DihedralGroup.sr i, DihedralGroup.orderOf_sr i⟩
        left_inv := by
          intro x
          rcases x with ⟨y, h⟩
          cases y with
          | r i => exact False.elim (orderOf_r_ne_two i h)
          | sr i => rfl
        right_inv := by
          intro i
          rfl }
    rw [Fintype.card_congr e2]
    simp
  · let e7 : {x : D7 // orderOf x = 7} ≃ {i : ZMod 7 // i ≠ 0} :=
      { toFun := fun x =>
          match x with
          | ⟨y, h⟩ =>
            match y with
            | DihedralGroup.r i => ⟨i, (orderOf_r_eq_seven_iff i).1 h⟩
            | DihedralGroup.sr i =>
                False.elim (by
                  rw [DihedralGroup.orderOf_sr] at h
                  norm_num at h)
        invFun := fun i => ⟨DihedralGroup.r i.1, (orderOf_r_eq_seven_iff i.1).2 i.2⟩
        left_inv := by
          intro x
          rcases x with ⟨y, h⟩
          cases y with
          | r i => rfl
          | sr i =>
              rw [DihedralGroup.orderOf_sr] at h
              norm_num at h
        right_inv := by
          intro i
          rfl }
    rw [Fintype.card_congr e7]
    rw [Fintype.card_subtype_compl (fun i : ZMod 7 => i = 0)]
    have hcard : Fintype.card (ZMod 7) = 7 := by simp
    rw [hcard]
    have hone : Fintype.card {i : ZMod 7 // i = 0} = 1 := Fintype.card_subtype_eq 0
    rw [hone]

lemma classify_order_fourteen :
    ∀ (G : Type*) [Group G], Nat.card G = 14 →
      Nonempty (G ≃* C14) ∨ Nonempty (G ≃* D7) := by
  intro G _ hcard
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h7dvd : 7 ∣ Nat.card G := by rw [hcard]; norm_num
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 h7dvd
  have h2dvd : 2 ∣ Nat.card G := by rw [hcard]; norm_num
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 h2dvd
  have hbpow : b ^ 2 = 1 := by simpa [hb] using pow_orderOf_eq_one b
  have hb2 : b * b = 1 := by simpa [pow_two] using hbpow
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  let H : Subgroup G := Subgroup.zpowers a
  have hHcard : Nat.card H = 7 := by
    change Nat.card (Subgroup.zpowers a) = 7
    rw [Nat.card_zpowers, ha]
  have hHindex : H.index = 2 := by
    rw [Subgroup.index_eq_card_div]
    rw [hcard, hHcard]
  have hHnormal : H.Normal := Subgroup.normal_of_index_eq_two hHindex
  have hb_not_mem_H : b ∉ H := by
    intro hbmem
    have hdvd : orderOf b ∣ orderOf a := orderOf_dvd_of_mem_zpowers hbmem
    rw [hb, ha] at hdvd
    norm_num at hdvd
  have hcH : b * a * b⁻¹ ∈ H := hHnormal.conj_mem a (Subgroup.mem_zpowers a) b
  obtain ⟨j, hj⟩ := (Subgroup.mem_zpowers_iff (g := a)).1 hcH
  have hjsq : (j : ZMod 7) ^ 2 = 1 := twist_square_one ha hb hj.symm
  have hj_cases : (j : ZMod 7) = 1 ∨ (j : ZMod 7) = 6 :=
    (solutions_mod_seven (j : ZMod 7)).1 hjsq
  rcases hj_cases with hj1 | hj6
  · have hmod : j ≡ (1 : ℤ) [ZMOD 7] := by
      apply (ZMod.intCast_eq_intCast_iff j 1 7).1
      simpa using hj1
    have haj : a ^ j = a := by
      have h' : a ^ j = a ^ (1 : ℤ) := by
        exact (zpow_eq_zpow_iff_modEq (x := a) (m := j) (n := 1)).2 (by simpa [ha] using hmod)
      simpa using h'
    have hconj : b * a * b⁻¹ = a := hj.symm.trans haj
    have hba : b * a = a * b := by
      calc
        b * a = (b * a * b⁻¹) * b := by group
        _ = a * b := by rw [hconj]
    have hcomm : Commute a b := hba.symm
    have horder : orderOf (a * b) = 14 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
    have hcyc : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (by rw [horder, hcard])
    left
    have hcardC : Nat.card C14 = 14 := by simp [C14]
    exact ⟨mulEquivOfCyclicCardEq (hG := hcyc) (hH := inferInstance) (by rw [hcard, hcardC])⟩
  · have hmod : j ≡ (-1 : ℤ) [ZMOD 7] := by
      apply (ZMod.intCast_eq_intCast_iff j (-1) 7).1
      simpa [six_eq_neg_one] using hj6
    have haj : a ^ j = a⁻¹ := by
      have h' : a ^ j = a ^ (-1 : ℤ) := by
        exact (zpow_eq_zpow_iff_modEq (x := a) (m := j) (n := -1)).2 (by simpa [ha] using hmod)
      simpa using h'
    have hconj : b * a * b⁻¹ = a⁻¹ := by
      simpa using hj.symm.trans haj
    let gH : H := ⟨a, Subgroup.mem_zpowers a⟩
    have hgen : ∀ x : H, x ∈ Subgroup.zpowers gH := by
      intro x
      obtain ⟨k, hk⟩ := (Subgroup.mem_zpowers_iff (g := a)).1 x.2
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      ext
      simpa using hk
    let eZ : Multiplicative (ZMod 7) ≃* H :=
      zmodMulEquivOfGenerator (G := H) (g := gH) hgen hHcard
    let P : Multiplicative (ZMod 7) →* G := H.subtype.comp eZ.toMonoidHom
    have hP_apply (i : ZMod 7) : P (Multiplicative.ofAdd i) = a ^ (i.val : ℤ) := by
      have hi : Multiplicative.ofAdd i =
          Multiplicative.ofAdd ((i.val : ℤ) : ZMod 7) := by
        congr 1
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have h1 : P (Multiplicative.ofAdd ((i.val : ℤ) : ZMod 7)) = a ^ (i.val : ℤ) := by
        change (Subtype.val ((zmodMulEquivOfGenerator (G := H) (g := gH) hgen hHcard)
          (Multiplicative.ofAdd ((i.val : ℤ) : ZMod 7)))) = a ^ (i.val : ℤ)
        rw [zmodMulEquivOfGenerator_apply_ofAdd_intCast]
        simp [gH]
      rw [hi]
      exact h1
    have hP_neg (i : ZMod 7) :
        P (Multiplicative.ofAdd (-i)) = (P (Multiplicative.ofAdd i))⁻¹ := by
      simp [map_inv]
    have hconj_P (i : ZMod 7) :
        b * P (Multiplicative.ofAdd i) * b⁻¹ = (P (Multiplicative.ofAdd i))⁻¹ := by
      rw [hP_apply i]
      rw [← conj_zpow]
      rw [hconj]
      simp
    have hconj_P' (i : ZMod 7) :
        b * P (Multiplicative.ofAdd i) * b = (P (Multiplicative.ofAdd i))⁻¹ := by
      simpa [hb_inv] using hconj_P i
    have hP_conj_left (i : ZMod 7) :
        P (Multiplicative.ofAdd i) * b = b * (P (Multiplicative.ofAdd i))⁻¹ := by
      calc
        P (Multiplicative.ofAdd i) * b
            = (b * b) * (P (Multiplicative.ofAdd i) * b) := by
                rw [hb2]; simp
        _ = b * (b * P (Multiplicative.ofAdd i) * b) := by group
        _ = b * (P (Multiplicative.ofAdd i))⁻¹ := by rw [hconj_P' i]
    let F : DihedralGroup 7 → G
      | DihedralGroup.r i => P (Multiplicative.ofAdd i)
      | DihedralGroup.sr i => b * P (Multiplicative.ofAdd i)
    have hF_mul : ∀ x y : DihedralGroup 7, F (x * y) = F x * F y := by
      intro x y
      cases x with
      | r i =>
        cases y with
        | r j =>
          simp only [F, DihedralGroup.r_mul_r]
          rw [← map_mul P]
          rfl
        | sr j =>
          simp only [F, DihedralGroup.r_mul_sr]
          have h : P (Multiplicative.ofAdd i) * (b * P (Multiplicative.ofAdd j)) =
              b * P (Multiplicative.ofAdd (j - i)) := by
            calc
              P (Multiplicative.ofAdd i) * (b * P (Multiplicative.ofAdd j))
                  = (P (Multiplicative.ofAdd i) * b) * P (Multiplicative.ofAdd j) := by group
              _ = (b * (P (Multiplicative.ofAdd i))⁻¹) * P (Multiplicative.ofAdd j) := by
                    rw [hP_conj_left]
              _ = b * (P (Multiplicative.ofAdd (-i)) * P (Multiplicative.ofAdd j)) := by
                    rw [← hP_neg i]; group
              _ = b * P (Multiplicative.ofAdd (-i) * Multiplicative.ofAdd j) := by
                    rw [map_mul]
              _ = b * P (Multiplicative.ofAdd (j - i)) := by
                    congr 2
                    change Multiplicative.ofAdd (-i + j) = Multiplicative.ofAdd (j - i)
                    congr 1
                    ring
          exact h.symm
      | sr i =>
        cases y with
        | r j =>
          simp only [F, DihedralGroup.sr_mul_r]
          rw [mul_assoc, ← map_mul P]
          rfl
        | sr j =>
          simp only [F, DihedralGroup.sr_mul_sr]
          have h : (b * P (Multiplicative.ofAdd i)) * (b * P (Multiplicative.ofAdd j)) =
              P (Multiplicative.ofAdd (j - i)) := by
            calc
              (b * P (Multiplicative.ofAdd i)) * (b * P (Multiplicative.ofAdd j))
                  = (b * P (Multiplicative.ofAdd i) * b) * P (Multiplicative.ofAdd j) := by group
              _ = (P (Multiplicative.ofAdd i))⁻¹ * P (Multiplicative.ofAdd j) := by
                    rw [hconj_P' i]
              _ = P (Multiplicative.ofAdd (-i)) * P (Multiplicative.ofAdd j) := by
                    rw [hP_neg i]
              _ = P (Multiplicative.ofAdd (-i) * Multiplicative.ofAdd j) := by
                    rw [← map_mul P]
              _ = P (Multiplicative.ofAdd (j - i)) := by
                    congr 1
                    change Multiplicative.ofAdd (-i + j) = Multiplicative.ofAdd (j - i)
                    congr 1
                    ring
          exact h.symm
    have hP_inj : Function.Injective P := by
      intro x y hxy
      apply eZ.injective
      apply Subtype.ext
      exact hxy
    have hP_mem (x : Multiplicative (ZMod 7)) : P x ∈ H := by
      change (eZ x : G) ∈ H
      exact (eZ x).2
    have hF_inj : Function.Injective F := by
      intro x y hxy
      cases x with
      | r i =>
        cases y with
        | r j =>
          simp only [F] at hxy
          have hof : Multiplicative.ofAdd i = Multiplicative.ofAdd j := hP_inj hxy
          have hij : i = j := by
            have := congrArg Multiplicative.toAdd hof
            simpa using this
          subst hij
          rfl
        | sr j =>
          simp only [F] at hxy
          have hbH : b ∈ H := by
            have hbeq : b = P (Multiplicative.ofAdd i) * (P (Multiplicative.ofAdd j))⁻¹ := by
              calc
                b = (b * P (Multiplicative.ofAdd j)) *
                    (P (Multiplicative.ofAdd j))⁻¹ := by group
                _ = P (Multiplicative.ofAdd i) *
                    (P (Multiplicative.ofAdd j))⁻¹ := by rw [← hxy]
            rw [hbeq]
            exact H.mul_mem (hP_mem _) (H.inv_mem (hP_mem _))
          exact False.elim (hb_not_mem_H hbH)
      | sr i =>
        cases y with
        | r j =>
          simp only [F] at hxy
          have hbH : b ∈ H := by
            have hbeq : b = P (Multiplicative.ofAdd j) * (P (Multiplicative.ofAdd i))⁻¹ := by
              calc
                b = (b * P (Multiplicative.ofAdd i)) *
                    (P (Multiplicative.ofAdd i))⁻¹ := by group
                _ = P (Multiplicative.ofAdd j) *
                    (P (Multiplicative.ofAdd i))⁻¹ := by rw [hxy]
            rw [hbeq]
            exact H.mul_mem (hP_mem _) (H.inv_mem (hP_mem _))
          exact False.elim (hb_not_mem_H hbH)
        | sr j =>
          simp only [F] at hxy
          have hPij : P (Multiplicative.ofAdd i) = P (Multiplicative.ofAdd j) := by
            exact mul_left_cancel hxy
          have hof : Multiplicative.ofAdd i = Multiplicative.ofAdd j := hP_inj hPij
          have hij : i = j := by
            have := congrArg Multiplicative.toAdd hof
            simpa using this
          subst hij
          rfl
    let fHom : D7 →ₙ* G := ⟨F, hF_mul⟩
    have hbij : Function.Bijective fHom := by
      refine hF_inj.bijective_of_nat_card_le ?_
      rw [hcard, DihedralGroup.nat_card]
    exact Or.inr ⟨(MulEquiv.ofBijective fHom hbij).symm⟩

theorem main :
    ((1 : ZMod 7)^2 = 1 ∧ (2 : ZMod 7)^2 = 4 ∧ (3 : ZMod 7)^2 = 2 ∧
     (4 : ZMod 7)^2 = 2 ∧ (5 : ZMod 7)^2 = 4 ∧ (6 : ZMod 7)^2 = 1) ∧
    (∀ t : ZMod 7, t^2 = 1 ↔ t = 1 ∨ t = 6) ∧
    ((6 : ZMod 7) = -1) ∧
    (∀ {G : Type*} [Group G] {a b : G} {j : ℤ},
      orderOf a = 7 → orderOf b = 2 → b * a * b⁻¹ = a ^ j →
        (j : ZMod 7)^2 = 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 14 →
      Nonempty (G ≃* C14) ∨ Nonempty (G ≃* D7)) ∧
    (Fintype.card {x : C14 // orderOf x = 2} = 1 ∧
     Fintype.card {x : C14 // orderOf x = 7} = 6 ∧
     Fintype.card {x : C14 // orderOf x = 14} = 6) ∧
    (Fintype.card {x : D7 // orderOf x = 2} = 7 ∧
     Fintype.card {x : D7 // orderOf x = 7} = 6) := by
  exact ⟨squares_mod_seven, solutions_mod_seven, six_eq_neg_one,
    fun ha hb hconj => twist_square_one ha hb hconj,
    classify_order_fourteen, C14_counts, D7_counts⟩

end Arche.Lessons.EasyPieces.OrderFourteen
