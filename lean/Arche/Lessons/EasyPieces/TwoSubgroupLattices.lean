import Mathlib

/-! Certificate of `grp.order.eg-s3-and-c3xc3`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.TwoSubgroupLattices

abbrev S3 := Equiv.Perm (Fin 3)
abbrev C3C3 := ZMod 3 × ZMod 3

def sw01 : S3 := Equiv.swap (0 : Fin 3) 1
def sw02 : S3 := Equiv.swap (0 : Fin 3) 2
def sw12 : S3 := Equiv.swap (1 : Fin 3) 2
def cyc01 : S3 := sw01 * sw12
def cyc02 : S3 := sw02 * sw12

def s01 : Subgroup S3 := Subgroup.zpowers sw01
def s02 : Subgroup S3 := Subgroup.zpowers sw02
def s12 : Subgroup S3 := Subgroup.zpowers sw12
def sA3 : Subgroup S3 := alternatingGroup (Fin 3)

def v10 : C3C3 := ((1 : ZMod 3), (0 : ZMod 3))
def v01 : C3C3 := ((0 : ZMod 3), (1 : ZMod 3))
def v11 : C3C3 := ((1 : ZMod 3), (1 : ZMod 3))
def v12 : C3C3 := ((1 : ZMod 3), (2 : ZMod 3))
def v20 : C3C3 := ((2 : ZMod 3), (0 : ZMod 3))
def v02 : C3C3 := ((0 : ZMod 3), (2 : ZMod 3))
def v22 : C3C3 := ((2 : ZMod 3), (2 : ZMod 3))
def v21 : C3C3 := ((2 : ZMod 3), (1 : ZMod 3))

def a10 : AddSubgroup C3C3 := AddSubgroup.zmultiples v10
def a01 : AddSubgroup C3C3 := AddSubgroup.zmultiples v01
def a11 : AddSubgroup C3C3 := AddSubgroup.zmultiples v11
def a12 : AddSubgroup C3C3 := AddSubgroup.zmultiples v12

lemma S3_cases : ∀ σ : S3,
    σ = 1 ∨ σ = sw01 ∨ σ = sw02 ∨ σ = sw12 ∨ σ = cyc01 ∨ σ = cyc02 := by decide
lemma cyc01_sq_ne_one : cyc01 ^ 2 ≠ 1 := by decide
lemma cyc02_sq_ne_one : cyc02 ^ 2 ≠ 1 := by decide
lemma sw01_cube_ne_one : sw01 ^ 3 ≠ 1 := by decide
lemma sw02_cube_ne_one : sw02 ^ 3 ≠ 1 := by decide
lemma sw12_cube_ne_one : sw12 ^ 3 ≠ 1 := by decide

lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]; norm_num
lemma card_C3C3 : Nat.card C3C3 = 9 := by
  rw [Nat.card_eq_fintype_card]; simp [C3C3]
lemma card_sA3 : Nat.card sA3 = 3 := by
  rw [sA3, nat_card_alternatingGroup]; norm_num

lemma orderOf_sw01 : orderOf sw01 = 2 := by
  have h : Nat.card s01 = 2 := by
    rw [s01, Nat.card_zpowers]
    exact (Equiv.Perm.swap_isSwap_iff.mpr (by decide : (0 : Fin 3) ≠ 1)).orderOf
  rwa [s01, Nat.card_zpowers] at h
lemma orderOf_sw02 : orderOf sw02 = 2 := by
  have h : Nat.card s02 = 2 := by
    rw [s02, Nat.card_zpowers]
    exact (Equiv.Perm.swap_isSwap_iff.mpr (by decide : (0 : Fin 3) ≠ 2)).orderOf
  rwa [s02, Nat.card_zpowers] at h
lemma orderOf_sw12 : orderOf sw12 = 2 := by
  have h : Nat.card s12 = 2 := by
    rw [s12, Nat.card_zpowers]
    exact (Equiv.Perm.swap_isSwap_iff.mpr (by decide : (1 : Fin 3) ≠ 2)).orderOf
  rwa [s12, Nat.card_zpowers] at h

lemma card_s01 : Nat.card s01 = 2 := by rw [s01, Nat.card_zpowers, orderOf_sw01]
lemma card_s02 : Nat.card s02 = 2 := by rw [s02, Nat.card_zpowers, orderOf_sw02]
lemma card_s12 : Nat.card s12 = 2 := by rw [s12, Nat.card_zpowers, orderOf_sw12]

lemma S3_order_two_cases (σ : S3) (h : orderOf σ = 2) :
    σ = sw01 ∨ σ = sw02 ∨ σ = sw12 := by
  rcases S3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · have h2 : cyc01 ^ 2 = 1 := by simpa [h] using pow_orderOf_eq_one cyc01
    exact False.elim (cyc01_sq_ne_one h2)
  · have h2 : cyc02 ^ 2 = 1 := by simpa [h] using pow_orderOf_eq_one cyc02
    exact False.elim (cyc02_sq_ne_one h2)

lemma S3_order_three_cases (σ : S3) (h : orderOf σ = 3) :
    σ = cyc01 ∨ σ = cyc02 := by
  rcases S3_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at h
  · have h3 : sw01 ^ 3 = 1 := by simpa [h] using pow_orderOf_eq_one sw01
    exact False.elim (sw01_cube_ne_one h3)
  · have h3 : sw02 ^ 3 = 1 := by simpa [h] using pow_orderOf_eq_one sw02
    exact False.elim (sw02_cube_ne_one h3)
  · have h3 : sw12 ^ 3 = 1 := by simpa [h] using pow_orderOf_eq_one sw12
    exact False.elim (sw12_cube_ne_one h3)
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sw01_isSwap : sw01.IsSwap :=
  Equiv.Perm.swap_isSwap_iff.mpr (by decide : (0 : Fin 3) ≠ 1)
lemma sw12_isSwap : sw12.IsSwap :=
  Equiv.Perm.swap_isSwap_iff.mpr (by decide : (1 : Fin 3) ≠ 2)
lemma sw02_isSwap : sw02.IsSwap :=
  Equiv.Perm.swap_isSwap_iff.mpr (by decide : (0 : Fin 3) ≠ 2)
lemma cyc01_mem_alt : cyc01 ∈ sA3 := by
  rw [sA3]; exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap sw01_isSwap sw12_isSwap
lemma cyc02_mem_alt : cyc02 ∈ sA3 := by
  rw [sA3]; exact Equiv.Perm.mul_mem_alternatingGroup_of_isSwap sw02_isSwap sw12_isSwap

lemma S3_subgroup_cases (H : Subgroup S3) :
    H = ⊥ ∨ H = s01 ∨ H = s02 ∨ H = s12 ∨ H = sA3 ∨ H = ⊤ := by
  let n := Nat.card H
  have hn : Nat.card H = n := rfl
  have hcardH : Nat.card H ∣ Nat.card S3 := Subgroup.card_subgroup_dvd_card H
  rw [card_S3] at hcardH
  have hdiv : n ∣ 6 := by rw [← hn]; exact hcardH
  have hpos : 0 < n := by rw [← hn]; exact Nat.card_pos
  have hle : n ≤ 6 := Nat.le_of_dvd (by decide) hdiv
  interval_cases n
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H (by rw [hn]))
  · have hne_bot : H ≠ ⊥ := by
      intro hbot
      have h1 : Nat.card H = 1 := (Subgroup.eq_bot_iff_card (H := H)).mp hbot
      rw [hn] at h1; norm_num at h1
    rcases Subgroup.bot_or_exists_ne_one H with hbot | ⟨x, hxH, hx1⟩
    · exact False.elim (hne_bot hbot)
    have hxord_div : orderOf x ∣ 2 := by simpa [hn] using Subgroup.orderOf_dvd_natCard H hxH
    have hxord_ne1 : orderOf x ≠ 1 := by rw [Ne, orderOf_eq_one_iff]; exact hx1
    let m := orderOf x
    have hm : orderOf x = m := rfl
    have hmdiv : m ∣ 2 := by rw [← hm]; exact hxord_div
    have hmpos : 0 < m := by rw [← hm]; exact orderOf_pos x
    have hmle : m ≤ 2 := Nat.le_of_dvd (by decide) hmdiv
    interval_cases m
    · exact False.elim (hxord_ne1 (by rw [hm]))
    · have hxord : orderOf x = 2 := by rw [hm]
      have hzH : Subgroup.zpowers x = H :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH)
          (by rw [Nat.card_zpowers, hxord, hn])
      rcases S3_order_two_cases x hxord with hx | hx | hx
      · exact Or.inr (Or.inl (by rw [← hzH, hx, s01]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hzH, hx, s02])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzH, hx, s12]))))
  · have hne_bot : H ≠ ⊥ := by
      intro hbot
      have h1 : Nat.card H = 1 := (Subgroup.eq_bot_iff_card (H := H)).mp hbot
      rw [hn] at h1; norm_num at h1
    rcases Subgroup.bot_or_exists_ne_one H with hbot | ⟨x, hxH, hx1⟩
    · exact False.elim (hne_bot hbot)
    have hxord_div : orderOf x ∣ 3 := by simpa [hn] using Subgroup.orderOf_dvd_natCard H hxH
    have hxord_ne1 : orderOf x ≠ 1 := by rw [Ne, orderOf_eq_one_iff]; exact hx1
    let m := orderOf x
    have hm : orderOf x = m := rfl
    have hmdiv : m ∣ 3 := by rw [← hm]; exact hxord_div
    have hmpos : 0 < m := by rw [← hm]; exact orderOf_pos x
    have hmle : m ≤ 3 := Nat.le_of_dvd (by decide) hmdiv
    interval_cases m
    · exact False.elim (hxord_ne1 (by rw [hm]))
    · norm_num at hmdiv
    · have hxord : orderOf x = 3 := by rw [hm]
      have hzH : Subgroup.zpowers x = H :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH)
          (by rw [Nat.card_zpowers, hxord, hn])
      rcases S3_order_three_cases x hxord with hx | hx
      · have hmem : x ∈ sA3 := by simpa [hx] using cyc01_mem_alt
        have hleA : Subgroup.zpowers x ≤ sA3 := Subgroup.zpowers_le.mpr hmem
        have hzA : Subgroup.zpowers x = sA3 :=
          Subgroup.eq_of_le_of_card_ge hleA
            (by rw [Nat.card_zpowers, hxord, card_sA3])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzH]; exact hzA)))))
      · have hmem : x ∈ sA3 := by simpa [hx] using cyc02_mem_alt
        have hleA : Subgroup.zpowers x ≤ sA3 := Subgroup.zpowers_le.mpr hmem
        have hzA : Subgroup.zpowers x = sA3 :=
          Subgroup.eq_of_le_of_card_ge hleA
            (by rw [Nat.card_zpowers, hxord, card_sA3])
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzH]; exact hzA)))))
  · simp at hdiv
  · simp at hdiv
  · have htop : Nat.card H = Nat.card S3 := by rw [card_S3]; exact hn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subgroup.eq_top_of_card_eq H htop)))))

lemma three_nsmul_zero (x : C3C3) : (3 : ℕ) • x = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  rcases x with ⟨a, b⟩
  ext <;> simp [nsmul_eq_mul, h3]

lemma C3C3_cases : ∀ x : C3C3,
    x = 0 ∨ x = v10 ∨ x = v01 ∨ x = v11 ∨ x = v12 ∨
      x = v20 ∨ x = v02 ∨ x = v22 ∨ x = v21 := by decide

lemma addOrderOf_v10 : addOrderOf v10 = 3 := by
  apply addOrderOf_eq_prime
  · exact three_nsmul_zero v10
  · decide
lemma addOrderOf_v01 : addOrderOf v01 = 3 := by
  apply addOrderOf_eq_prime
  · exact three_nsmul_zero v01
  · decide
lemma addOrderOf_v11 : addOrderOf v11 = 3 := by
  apply addOrderOf_eq_prime
  · exact three_nsmul_zero v11
  · decide
lemma addOrderOf_v12 : addOrderOf v12 = 3 := by
  apply addOrderOf_eq_prime
  · exact three_nsmul_zero v12
  · decide

lemma card_a10 : Nat.card a10 = 3 := by rw [a10, Nat.card_zmultiples, addOrderOf_v10]
lemma card_a01 : Nat.card a01 = 3 := by rw [a01, Nat.card_zmultiples, addOrderOf_v01]
lemma card_a11 : Nat.card a11 = 3 := by rw [a11, Nat.card_zmultiples, addOrderOf_v11]
lemma card_a12 : Nat.card a12 = 3 := by rw [a12, Nat.card_zmultiples, addOrderOf_v12]

lemma zmultiples_eq_of_mem {G : Type*} [AddGroup G] {x y : G}
    (hy : y ∈ AddSubgroup.zmultiples x) (hx : x ∈ AddSubgroup.zmultiples y) :
    AddSubgroup.zmultiples x = AddSubgroup.zmultiples y :=
  le_antisymm (AddSubgroup.zmultiples_le.mpr hx) (AddSubgroup.zmultiples_le.mpr hy)

lemma zmultiples_v20 : AddSubgroup.zmultiples v20 = a10 := by
  unfold a10; apply zmultiples_eq_of_mem
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
lemma zmultiples_v02 : AddSubgroup.zmultiples v02 = a01 := by
  unfold a01; apply zmultiples_eq_of_mem
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
lemma zmultiples_v22 : AddSubgroup.zmultiples v22 = a11 := by
  unfold a11; apply zmultiples_eq_of_mem
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
lemma zmultiples_v21 : AddSubgroup.zmultiples v21 = a12 := by
  unfold a12; apply zmultiples_eq_of_mem
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩
  · rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨2, by decide⟩

lemma C3C3_subgroup_cases (K : AddSubgroup C3C3) :
    K = ⊥ ∨ K = a10 ∨ K = a01 ∨ K = a11 ∨ K = a12 ∨ K = ⊤ := by
  let n := Nat.card K
  have hn : Nat.card K = n := rfl
  have hcardK : Nat.card K ∣ Nat.card C3C3 := AddSubgroup.card_addSubgroup_dvd_card K
  rw [card_C3C3] at hcardK
  have hdiv : n ∣ 9 := by rw [← hn]; exact hcardK
  have hpos : 0 < n := by rw [← hn]; exact Nat.card_pos
  have hle : n ≤ 9 := Nat.le_of_dvd (by decide) hdiv
  interval_cases n
  · exact Or.inl (AddSubgroup.eq_bot_of_card_eq K (by rw [hn]))
  · norm_num at hdiv
  · have hne_bot : K ≠ ⊥ := by
      intro hbot
      have h1 : Nat.card K = 1 := (AddSubgroup.eq_bot_iff_card (H := K)).mp hbot
      rw [hn] at h1; norm_num at h1
    rcases AddSubgroup.bot_or_exists_ne_zero K with hbot | ⟨x, hxK, hx0⟩
    · exact False.elim (hne_bot hbot)
    have hxord : addOrderOf x = 3 := by
      apply addOrderOf_eq_prime
      · exact three_nsmul_zero x
      · exact hx0
    have hzK : AddSubgroup.zmultiples x = K :=
      AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hxK)
        (by rw [Nat.card_zmultiples, hxord, hn])
    rcases C3C3_cases x with hx | hx | hx | hx | hx | hx | hx | hx | hx
    · exact False.elim (hx0 hx)
    · exact Or.inr (Or.inl (by rw [← hzK, hx, a10]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, a01])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, a11]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, a12])))))
    · exact Or.inr (Or.inl (by rw [← hzK, hx, zmultiples_v20]))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, zmultiples_v02])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, zmultiples_v22]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← hzK, hx, zmultiples_v21])))))
  · norm_num at hdiv
  · norm_num at hdiv
  · norm_num at hdiv
  · norm_num at hdiv
  · norm_num at hdiv
  · have htop : Nat.card K = Nat.card C3C3 := by rw [card_C3C3]; exact hn
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (AddSubgroup.eq_top_of_card_eq K htop)))))

lemma mem_zpowers_of_order_two {G : Type*} [Group G] [Finite G] [DecidableEq G]
    {x y : G} (hx : orderOf x = 2) :
    y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
  rw [mem_zpowers_iff_mem_range_orderOf, hx]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; interval_cases a <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩

lemma mem_zmultiples_of_addOrder_three {G : Type*} [AddGroup G] [Finite G] [DecidableEq G]
    {x y : G} (hx : addOrderOf x = 3) :
    y ∈ AddSubgroup.zmultiples x ↔ y = 0 ∨ y = x ∨ y = (2 : ℕ) • x := by
  rw [mem_zmultiples_iff_mem_range_addOrderOf, hx]
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; interval_cases a <;> simp [two_nsmul]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨2, by decide, rfl⟩

lemma sw01_ne_one : sw01 ≠ 1 := by decide
lemma sw01_ne_sw02 : sw01 ≠ sw02 := by decide
lemma sw01_ne_sw12 : sw01 ≠ sw12 := by decide
lemma sw02_ne_sw12 : sw02 ≠ sw12 := by decide

@[simp] lemma s01_ne_s02 : s01 ≠ s02 := by
  intro h
  have hmem : sw01 ∈ s02 := by rw [← h]; exact Subgroup.mem_zpowers sw01
  rw [s02, mem_zpowers_of_order_two orderOf_sw02] at hmem
  rcases hmem with h1 | h2
  · exact sw01_ne_one h1
  · exact sw01_ne_sw02 h2
@[simp] lemma s02_ne_s01 : s02 ≠ s01 := Ne.symm s01_ne_s02
@[simp] lemma s01_ne_s12 : s01 ≠ s12 := by
  intro h
  have hmem : sw01 ∈ s12 := by rw [← h]; exact Subgroup.mem_zpowers sw01
  rw [s12, mem_zpowers_of_order_two orderOf_sw12] at hmem
  rcases hmem with h1 | h2
  · exact sw01_ne_one h1
  · exact sw01_ne_sw12 h2
@[simp] lemma s12_ne_s01 : s12 ≠ s01 := Ne.symm s01_ne_s12
@[simp] lemma s02_ne_s12 : s02 ≠ s12 := by
  intro h
  have hmem : sw02 ∈ s12 := by rw [← h]; exact Subgroup.mem_zpowers sw02
  rw [s12, mem_zpowers_of_order_two orderOf_sw12] at hmem
  rcases hmem with h1 | h2
  · exact (by decide : sw02 ≠ 1) h1
  · exact sw02_ne_sw12 h2
@[simp] lemma s12_ne_s02 : s12 ≠ s02 := Ne.symm s02_ne_s12

@[simp] lemma a10_ne_a01 : a10 ≠ a01 := by
  intro h
  have hmem : v10 ∈ a01 := by rw [← h]; exact AddSubgroup.mem_zmultiples v10
  rw [a01, mem_zmultiples_of_addOrder_three addOrderOf_v01] at hmem
  have hnot : ¬ (v10 = 0 ∨ v10 = v01 ∨ v10 = (2 : ℕ) • v01) := by decide
  exact hnot hmem
@[simp] lemma a10_ne_a11 : a10 ≠ a11 := by
  intro h
  have hmem : v10 ∈ a11 := by rw [← h]; exact AddSubgroup.mem_zmultiples v10
  rw [a11, mem_zmultiples_of_addOrder_three addOrderOf_v11] at hmem
  have hnot : ¬ (v10 = 0 ∨ v10 = v11 ∨ v10 = (2 : ℕ) • v11) := by decide
  exact hnot hmem
@[simp] lemma a10_ne_a12 : a10 ≠ a12 := by
  intro h
  have hmem : v10 ∈ a12 := by rw [← h]; exact AddSubgroup.mem_zmultiples v10
  rw [a12, mem_zmultiples_of_addOrder_three addOrderOf_v12] at hmem
  have hnot : ¬ (v10 = 0 ∨ v10 = v12 ∨ v10 = (2 : ℕ) • v12) := by decide
  exact hnot hmem
@[simp] lemma a01_ne_a11 : a01 ≠ a11 := by
  intro h
  have hmem : v01 ∈ a11 := by rw [← h]; exact AddSubgroup.mem_zmultiples v01
  rw [a11, mem_zmultiples_of_addOrder_three addOrderOf_v11] at hmem
  have hnot : ¬ (v01 = 0 ∨ v01 = v11 ∨ v01 = (2 : ℕ) • v11) := by decide
  exact hnot hmem
@[simp] lemma a01_ne_a12 : a01 ≠ a12 := by
  intro h
  have hmem : v01 ∈ a12 := by rw [← h]; exact AddSubgroup.mem_zmultiples v01
  rw [a12, mem_zmultiples_of_addOrder_three addOrderOf_v12] at hmem
  have hnot : ¬ (v01 = 0 ∨ v01 = v12 ∨ v01 = (2 : ℕ) • v12) := by decide
  exact hnot hmem
@[simp] lemma a11_ne_a12 : a11 ≠ a12 := by
  intro h
  have hmem : v11 ∈ a12 := by rw [← h]; exact AddSubgroup.mem_zmultiples v11
  rw [a12, mem_zmultiples_of_addOrder_three addOrderOf_v12] at hmem
  have hnot : ¬ (v11 = 0 ∨ v11 = v12 ∨ v11 = (2 : ℕ) • v12) := by decide
  exact hnot hmem

@[simp] lemma s01_ne_bot : s01 ≠ ⊥ := by
  intro h
  have hc : Nat.card s01 = Nat.card (⊥ : Subgroup S3) := by rw [h]
  rw [card_s01, Subgroup.card_bot] at hc; norm_num at hc
@[simp] lemma s02_ne_bot : s02 ≠ ⊥ := by
  intro h
  have hc : Nat.card s02 = Nat.card (⊥ : Subgroup S3) := by rw [h]
  rw [card_s02, Subgroup.card_bot] at hc; norm_num at hc
@[simp] lemma s12_ne_bot : s12 ≠ ⊥ := by
  intro h
  have hc : Nat.card s12 = Nat.card (⊥ : Subgroup S3) := by rw [h]
  rw [card_s12, Subgroup.card_bot] at hc; norm_num at hc
@[simp] lemma sA3_ne_bot : sA3 ≠ ⊥ := by
  intro h
  have hc : Nat.card sA3 = Nat.card (⊥ : Subgroup S3) := by rw [h]
  rw [card_sA3, Subgroup.card_bot] at hc; norm_num at hc
@[simp] lemma s01_ne_top : s01 ≠ ⊤ := by
  intro h
  have hc : Nat.card s01 = Nat.card (⊤ : Subgroup S3) := by rw [h]
  rw [card_s01, Subgroup.card_top, card_S3] at hc; norm_num at hc
@[simp] lemma s02_ne_top : s02 ≠ ⊤ := by
  intro h
  have hc : Nat.card s02 = Nat.card (⊤ : Subgroup S3) := by rw [h]
  rw [card_s02, Subgroup.card_top, card_S3] at hc; norm_num at hc
@[simp] lemma s12_ne_top : s12 ≠ ⊤ := by
  intro h
  have hc : Nat.card s12 = Nat.card (⊤ : Subgroup S3) := by rw [h]
  rw [card_s12, Subgroup.card_top, card_S3] at hc; norm_num at hc
@[simp] lemma sA3_ne_top : sA3 ≠ ⊤ := by
  intro h
  have hc : Nat.card sA3 = Nat.card (⊤ : Subgroup S3) := by rw [h]
  rw [card_sA3, Subgroup.card_top, card_S3] at hc; norm_num at hc
@[simp] lemma s01_ne_sA3 : s01 ≠ sA3 := by
  intro h
  have hc : Nat.card s01 = Nat.card sA3 := by rw [h]
  rw [card_s01, card_sA3] at hc; norm_num at hc
@[simp] lemma sA3_ne_s01 : sA3 ≠ s01 := Ne.symm s01_ne_sA3
@[simp] lemma s02_ne_sA3 : s02 ≠ sA3 := by
  intro h
  have hc : Nat.card s02 = Nat.card sA3 := by rw [h]
  rw [card_s02, card_sA3] at hc; norm_num at hc
@[simp] lemma sA3_ne_s02 : sA3 ≠ s02 := Ne.symm s02_ne_sA3
@[simp] lemma s12_ne_sA3 : s12 ≠ sA3 := by
  intro h
  have hc : Nat.card s12 = Nat.card sA3 := by rw [h]
  rw [card_s12, card_sA3] at hc; norm_num at hc
@[simp] lemma sA3_ne_s12 : sA3 ≠ s12 := Ne.symm s12_ne_sA3

@[simp] lemma a10_ne_bot : a10 ≠ ⊥ := by
  intro h
  have hc : Nat.card a10 = Nat.card (⊥ : AddSubgroup C3C3) := by rw [h]
  rw [card_a10, AddSubgroup.card_bot] at hc; norm_num at hc
@[simp] lemma a01_ne_bot : a01 ≠ ⊥ := by
  intro h
  have hc : Nat.card a01 = Nat.card (⊥ : AddSubgroup C3C3) := by rw [h]
  rw [card_a01, AddSubgroup.card_bot] at hc; norm_num at hc
@[simp] lemma a11_ne_bot : a11 ≠ ⊥ := by
  intro h
  have hc : Nat.card a11 = Nat.card (⊥ : AddSubgroup C3C3) := by rw [h]
  rw [card_a11, AddSubgroup.card_bot] at hc; norm_num at hc
@[simp] lemma a12_ne_bot : a12 ≠ ⊥ := by
  intro h
  have hc : Nat.card a12 = Nat.card (⊥ : AddSubgroup C3C3) := by rw [h]
  rw [card_a12, AddSubgroup.card_bot] at hc; norm_num at hc
@[simp] lemma a10_ne_top : a10 ≠ ⊤ := by
  intro h
  have hc : Nat.card a10 = Nat.card (⊤ : AddSubgroup C3C3) := by rw [h]
  rw [card_a10, AddSubgroup.card_top, card_C3C3] at hc; norm_num at hc
@[simp] lemma a01_ne_top : a01 ≠ ⊤ := by
  intro h
  have hc : Nat.card a01 = Nat.card (⊤ : AddSubgroup C3C3) := by rw [h]
  rw [card_a01, AddSubgroup.card_top, card_C3C3] at hc; norm_num at hc
@[simp] lemma a11_ne_top : a11 ≠ ⊤ := by
  intro h
  have hc : Nat.card a11 = Nat.card (⊤ : AddSubgroup C3C3) := by rw [h]
  rw [card_a11, AddSubgroup.card_top, card_C3C3] at hc; norm_num at hc
@[simp] lemma a12_ne_top : a12 ≠ ⊤ := by
  intro h
  have hc : Nat.card a12 = Nat.card (⊤ : AddSubgroup C3C3) := by rw [h]
  rw [card_a12, AddSubgroup.card_top, card_C3C3] at hc; norm_num at hc

@[simp] lemma a01_ne_a10 : a01 ≠ a10 := Ne.symm a10_ne_a01
@[simp] lemma a11_ne_a10 : a11 ≠ a10 := Ne.symm a10_ne_a11
@[simp] lemma a12_ne_a10 : a12 ≠ a10 := Ne.symm a10_ne_a12
@[simp] lemma a11_ne_a01 : a11 ≠ a01 := Ne.symm a01_ne_a11
@[simp] lemma a12_ne_a01 : a12 ≠ a01 := Ne.symm a01_ne_a12
@[simp] lemma a12_ne_a11 : a12 ≠ a11 := Ne.symm a11_ne_a12

abbrev MS := {H : Subgroup S3 // H ≠ ⊥ ∧ H ≠ ⊤}
abbrev MA := {K : AddSubgroup C3C3 // K ≠ ⊥ ∧ K ≠ ⊤}

def midSEnum : Fin 4 → MS :=
  ![⟨s01, s01_ne_bot, s01_ne_top⟩,
    ⟨s02, s02_ne_bot, s02_ne_top⟩,
    ⟨s12, s12_ne_bot, s12_ne_top⟩,
    ⟨sA3, sA3_ne_bot, sA3_ne_top⟩]

def midAEnum : Fin 4 → MA :=
  ![⟨a10, a10_ne_bot, a10_ne_top⟩,
    ⟨a01, a01_ne_bot, a01_ne_top⟩,
    ⟨a11, a11_ne_bot, a11_ne_top⟩,
    ⟨a12, a12_ne_bot, a12_ne_top⟩]

lemma midSEnum_injective : Function.Injective midSEnum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [midSEnum, Subtype.ext_iff]
lemma midSEnum_surjective : Function.Surjective midSEnum := by
  intro H
  rcases S3_subgroup_cases H.1 with h | h | h | h | h | h
  · exact False.elim (H.2.1 h)
  · exact ⟨0, by apply Subtype.ext; simpa [midSEnum] using h.symm⟩
  · exact ⟨1, by apply Subtype.ext; simpa [midSEnum] using h.symm⟩
  · exact ⟨2, by apply Subtype.ext; simpa [midSEnum] using h.symm⟩
  · exact ⟨3, by apply Subtype.ext; simpa [midSEnum] using h.symm⟩
  · exact False.elim (H.2.2 h)

lemma midAEnum_injective : Function.Injective midAEnum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [midAEnum, Subtype.ext_iff]
lemma midAEnum_surjective : Function.Surjective midAEnum := by
  intro H
  rcases C3C3_subgroup_cases H.1 with h | h | h | h | h | h
  · exact False.elim (H.2.1 h)
  · exact ⟨0, by apply Subtype.ext; simpa [midAEnum] using h.symm⟩
  · exact ⟨1, by apply Subtype.ext; simpa [midAEnum] using h.symm⟩
  · exact ⟨2, by apply Subtype.ext; simpa [midAEnum] using h.symm⟩
  · exact ⟨3, by apply Subtype.ext; simpa [midAEnum] using h.symm⟩
  · exact False.elim (H.2.2 h)

noncomputable def midSEquivFin : MS ≃ Fin 4 :=
  (Equiv.ofBijective midSEnum ⟨midSEnum_injective, midSEnum_surjective⟩).symm
noncomputable def midAEquivFin : MA ≃ Fin 4 :=
  (Equiv.ofBijective midAEnum ⟨midAEnum_injective, midAEnum_surjective⟩).symm

lemma midS_card : Nat.card MS = 4 := Nat.card_eq_of_equiv_fin midSEquivFin
lemma midA_card : Nat.card MA = 4 := Nat.card_eq_of_equiv_fin midAEquivFin

lemma subgroup_inf_eq_bot_of_prime_card_distinct
    {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hp : (Nat.card H).Prime) (hq : (Nat.card K).Prime) (hHK : H ≠ K) :
    H ⊓ K = ⊥ := by
  have hd1 : Nat.card ↥(H ⊓ K) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
  have hd2 : Nat.card ↥(H ⊓ K) ∣ Nat.card K := Subgroup.card_dvd_of_le inf_le_right
  rcases (Nat.dvd_prime hp).mp hd1 with h1 | hpH
  · exact Subgroup.eq_bot_of_card_eq (H ⊓ K) h1
  · have hpq_dvd : Nat.card H ∣ Nat.card K := by rwa [hpH] at hd2
    have hpq : Nat.card H = Nat.card K := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd
    have heqH : H ⊓ K = H :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hpH])
    have hle : H ≤ K := inf_eq_left.mp heqH
    have hEq : H = K := Subgroup.eq_of_le_of_card_ge hle (by rw [hpq])
    exact False.elim (hHK hEq)

lemma subgroup_not_le_of_prime_card_distinct
    {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hp : (Nat.card H).Prime) (hq : (Nat.card K).Prime) (hHK : H ≠ K) :
    ¬ H ≤ K := by
  intro hle
  have hd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hle
  have hpq : Nat.card H = Nat.card K := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  have hEq : H = K := Subgroup.eq_of_le_of_card_ge hle (by rw [hpq])
  exact hHK hEq

lemma addSubgroup_inf_eq_bot_of_prime_card_distinct
    {G : Type*} [AddGroup G] [Finite G] {H K : AddSubgroup G}
    (hp : (Nat.card H).Prime) (hq : (Nat.card K).Prime) (hHK : H ≠ K) :
    H ⊓ K = ⊥ := by
  have hd1 : Nat.card ↥(H ⊓ K) ∣ Nat.card H := AddSubgroup.card_dvd_of_le inf_le_left
  have hd2 : Nat.card ↥(H ⊓ K) ∣ Nat.card K := AddSubgroup.card_dvd_of_le inf_le_right
  rcases (Nat.dvd_prime hp).mp hd1 with h1 | hpH
  · exact AddSubgroup.eq_bot_of_card_eq (H ⊓ K) h1
  · have hpq_dvd : Nat.card H ∣ Nat.card K := by rwa [hpH] at hd2
    have hpq : Nat.card H = Nat.card K := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd
    have heqH : H ⊓ K = H :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_left (by rw [hpH])
    have hle : H ≤ K := inf_eq_left.mp heqH
    have hEq : H = K := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hpq])
    exact False.elim (hHK hEq)

lemma addSubgroup_not_le_of_prime_card_distinct
    {G : Type*} [AddGroup G] [Finite G] {H K : AddSubgroup G}
    (hp : (Nat.card H).Prime) (hq : (Nat.card K).Prime) (hHK : H ≠ K) :
    ¬ H ≤ K := by
  intro hle
  have hd : Nat.card H ∣ Nat.card K := AddSubgroup.card_dvd_of_le hle
  have hpq : Nat.card H = Nat.card K := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  have hEq : H = K := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hpq])
  exact hHK hEq

lemma S3_middle_prime_card (H : Subgroup S3) (hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    (Nat.card H).Prime := by
  rcases S3_subgroup_cases H with h | h | h | h | h | h
  · exact False.elim (hb h)
  · rw [h, card_s01]; norm_num
  · rw [h, card_s02]; norm_num
  · rw [h, card_s12]; norm_num
  · rw [h, card_sA3]; norm_num
  · exact False.elim (ht h)

lemma C3C3_middle_prime_card (K : AddSubgroup C3C3) (hb : K ≠ ⊥) (ht : K ≠ ⊤) :
    (Nat.card K).Prime := by
  rcases C3C3_subgroup_cases K with h | h | h | h | h | h
  · exact False.elim (hb h)
  · rw [h, card_a10]; norm_num
  · rw [h, card_a01]; norm_num
  · rw [h, card_a11]; norm_num
  · rw [h, card_a12]; norm_num
  · exact False.elim (ht h)

lemma S3_middle_properties {H K : Subgroup S3}
    (hbH : H ≠ ⊥) (htH : H ≠ ⊤) (hbK : K ≠ ⊥) (htK : K ≠ ⊤) (hHK : H ≠ K) :
    H ⊓ K = ⊥ ∧ ¬ H ≤ K ∧ ¬ K ≤ H := by
  have hpH := S3_middle_prime_card H hbH htH
  have hpK := S3_middle_prime_card K hbK htK
  exact ⟨subgroup_inf_eq_bot_of_prime_card_distinct hpH hpK hHK,
    subgroup_not_le_of_prime_card_distinct hpH hpK hHK,
    subgroup_not_le_of_prime_card_distinct hpK hpH hHK.symm⟩

lemma C3C3_middle_properties {H K : AddSubgroup C3C3}
    (hbH : H ≠ ⊥) (htH : H ≠ ⊤) (hbK : K ≠ ⊥) (htK : K ≠ ⊤) (hHK : H ≠ K) :
    H ⊓ K = ⊥ ∧ ¬ H ≤ K ∧ ¬ K ≤ H := by
  have hpH := C3C3_middle_prime_card H hbH htH
  have hpK := C3C3_middle_prime_card K hbK htK
  exact ⟨addSubgroup_inf_eq_bot_of_prime_card_distinct hpH hpK hHK,
    addSubgroup_not_le_of_prime_card_distinct hpH hpK hHK,
    addSubgroup_not_le_of_prime_card_distinct hpK hpH hHK.symm⟩

abbrev PS := Subgroup S3
abbrev PA := AddSubgroup C3C3

noncomputable def extendToFun (g : MS ≃ MA) (H : PS) : PA := by
  classical
  exact if hb : H = ⊥ then ⊥
    else if ht : H = ⊤ then ⊤
    else (g ⟨H, hb, ht⟩ : PA)

noncomputable def extendInvFun (g : MS ≃ MA) (K : PA) : PS := by
  classical
  exact if hb : K = ⊥ then ⊥
    else if ht : K = ⊤ then ⊤
    else (g.symm ⟨K, hb, ht⟩ : PS)

lemma extendToFun_bot (g : MS ≃ MA) : extendToFun g ⊥ = ⊥ := by
  classical simp [extendToFun]
lemma extendToFun_top (g : MS ≃ MA) : extendToFun g ⊤ = ⊤ := by
  classical simp [extendToFun]
lemma extendToFun_mid (g : MS ≃ MA) (H : PS) (hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    extendToFun g H = (g ⟨H, hb, ht⟩ : PA) := by
  classical simp [extendToFun, hb, ht]

lemma extendInvFun_bot (g : MS ≃ MA) : extendInvFun g ⊥ = ⊥ := by
  classical simp [extendInvFun]
lemma extendInvFun_top (g : MS ≃ MA) : extendInvFun g ⊤ = ⊤ := by
  classical simp [extendInvFun]
lemma extendInvFun_mid (g : MS ≃ MA) (K : PA) (hb : K ≠ ⊥) (ht : K ≠ ⊤) :
    extendInvFun g K = (g.symm ⟨K, hb, ht⟩ : PS) := by
  classical simp [extendInvFun, hb, ht]

lemma extend_left_inv (g : MS ≃ MA) :
    Function.LeftInverse (extendInvFun g) (extendToFun g) := by
  intro H
  by_cases hb : H = ⊥
  · subst hb
    rw [extendToFun_bot, extendInvFun_bot]
  by_cases ht : H = ⊤
  · subst ht
    rw [extendToFun_top, extendInvFun_top]
  let M : MS := ⟨H, hb, ht⟩
  have hgm : (g M).1 ≠ ⊥ ∧ (g M).1 ≠ ⊤ := (g M).2
  calc
    extendInvFun g (extendToFun g H)
        = extendInvFun g (g M) := by rw [extendToFun_mid g H hb ht]
    _ = (g.symm (g M) : PS) := by
          simpa using extendInvFun_mid g (g M : PA) hgm.1 hgm.2
    _ = H := by simp [M]

lemma extend_right_inv (g : MS ≃ MA) :
    Function.RightInverse (extendInvFun g) (extendToFun g) := by
  intro K
  by_cases hb : K = ⊥
  · subst hb
    rw [extendInvFun_bot, extendToFun_bot]
  by_cases ht : K = ⊤
  · subst ht
    rw [extendInvFun_top, extendToFun_top]
  let M : MA := ⟨K, hb, ht⟩
  have hgm : (g.symm M).1 ≠ ⊥ ∧ (g.symm M).1 ≠ ⊤ := (g.symm M).2
  calc
    extendToFun g (extendInvFun g K)
        = extendToFun g (g.symm M) := by rw [extendInvFun_mid g K hb ht]
    _ = (g (g.symm M) : PA) := by
          simpa using extendToFun_mid g (g.symm M : PS) hgm.1 hgm.2
    _ = K := by simp [M]

noncomputable def extendEquiv (g : MS ≃ MA) : PS ≃ PA where
  toFun := extendToFun g
  invFun := extendInvFun g
  left_inv := extend_left_inv g
  right_inv := extend_right_inv g

lemma extend_mono (g : MS ≃ MA) : Monotone (extendToFun g) := by
  intro H K hHK
  by_cases hHb : H = ⊥
  · subst hHb
    rw [extendToFun_bot]
    exact bot_le
  by_cases hKt : K = ⊤
  · subst hKt
    rw [extendToFun_top]
    exact le_top
  by_cases hHt : H = ⊤
  · subst hHt
    have hKtop : K = ⊤ := by
      have h : (⊤ : PS) ≤ K := hHK
      exact top_le_iff.mp h
    rw [hKtop]
  by_cases hKb : K = ⊥
  · have hHbot : H = ⊥ := by
      have h : H ≤ (⊥ : PS) := by simpa [hKb] using hHK
      exact bot_unique h
    exact False.elim (hHb hHbot)
  by_cases hEq : H = K
  · subst hEq; exact le_rfl
  · have hnot := (S3_middle_properties hHb hHt hKb hKt hEq).2.1
    exact False.elim (hnot hHK)

lemma extendInv_mono (g : MS ≃ MA) : Monotone (extendInvFun g) := by
  intro H K hHK
  by_cases hHb : H = ⊥
  · subst hHb
    rw [extendInvFun_bot]
    exact bot_le
  by_cases hKt : K = ⊤
  · subst hKt
    rw [extendInvFun_top]
    exact le_top
  by_cases hHt : H = ⊤
  · subst hHt
    have hKtop : K = ⊤ := by
      have h : (⊤ : PA) ≤ K := hHK
      exact top_le_iff.mp h
    rw [hKtop]
  by_cases hKb : K = ⊥
  · have hHbot : H = ⊥ := by
      have h : H ≤ (⊥ : PA) := by simpa [hKb] using hHK
      exact bot_unique h
    exact False.elim (hHb hHbot)
  by_cases hEq : H = K
  · subst hEq; exact le_rfl
  · have hnot := (C3C3_middle_properties hHb hHt hKb hKt hEq).2.1
    exact False.elim (hnot hHK)

noncomputable def extendOrderIso (g : MS ≃ MA) : PS ≃o PA :=
  (extendEquiv g).toOrderIso (extend_mono g) (extendInv_mono g)

noncomputable def restrictFun (f : PS ≃o PA) (H : MS) : MA :=
  ⟨f H.1,
    by
      intro h
      apply H.2.1
      apply f.injective
      exact h.trans (f.map_bot).symm,
    by
      intro h
      apply H.2.2
      apply f.injective
      exact h.trans (f.map_top).symm⟩

noncomputable def restrictInv (f : PS ≃o PA) (K : MA) : MS :=
  ⟨f.symm K.1,
    by
      intro h
      apply K.2.1
      apply f.symm.injective
      exact h.trans (f.symm.map_bot).symm,
    by
      intro h
      apply K.2.2
      apply f.symm.injective
      exact h.trans (f.symm.map_top).symm⟩

noncomputable def restrictEquiv (f : PS ≃o PA) : MS ≃ MA where
  toFun := restrictFun f
  invFun := restrictInv f
  left_inv := by
    intro H
    apply Subtype.ext
    simp [restrictFun, restrictInv]
  right_inv := by
    intro K
    apply Subtype.ext
    simp [restrictFun, restrictInv]

lemma restrict_extend (g : MS ≃ MA) :
    restrictEquiv (extendOrderIso g) = g := by
  apply Equiv.ext
  intro H
  apply Subtype.ext
  change extendToFun g H.1 = (g H : PA)
  exact extendToFun_mid g H.1 H.2.1 H.2.2

lemma extend_restrict (f : PS ≃o PA) :
    extendOrderIso (restrictEquiv f) = f := by
  apply OrderIso.ext
  funext H
  by_cases hb : H = ⊥
  · subst hb
    change extendToFun (restrictEquiv f) ⊥ = f ⊥
    rw [extendToFun_bot, f.map_bot]
  by_cases ht : H = ⊤
  · subst ht
    change extendToFun (restrictEquiv f) ⊤ = f ⊤
    rw [extendToFun_top, f.map_top]
  · change extendToFun (restrictEquiv f) H = f H
    rw [extendToFun_mid (restrictEquiv f) H hb ht]
    rfl

noncomputable def orderIsoEquivMid : (PS ≃o PA) ≃ (MS ≃ MA) where
  toFun := restrictEquiv
  invFun := extendOrderIso
  left_inv := extend_restrict
  right_inv := restrict_extend

noncomputable def middleEquivOfBotTopEquiv (e : PS ≃ PA)
    (hb : e ⊥ = ⊥) (ht : e ⊤ = ⊤) : MS ≃ MA where
  toFun := fun H =>
    ⟨e H.1,
      by
        intro h
        apply H.2.1
        apply e.injective
        exact h.trans hb.symm,
      by
        intro h
        apply H.2.2
        apply e.injective
        exact h.trans ht.symm⟩
  invFun := fun K =>
    ⟨e.symm K.1,
      by
        intro h
        apply K.2.1
        apply e.symm.injective
        have hb' : e.symm (⊥ : PA) = ⊥ := by
          simpa using (congrArg e.symm hb).symm
        exact h.trans hb'.symm,
      by
        intro h
        apply K.2.2
        apply e.symm.injective
        have ht' : e.symm (⊤ : PA) = ⊤ := by
          simpa using (congrArg e.symm ht).symm
        exact h.trans ht'.symm⟩
  left_inv := by
    intro H; apply Subtype.ext; simp
  right_inv := by
    intro K; apply Subtype.ext; simp

lemma bot_top_equiv_is_orderIso (e : PS ≃ PA)
    (hb : e ⊥ = ⊥) (ht : e ⊤ = ⊤) :
    ∃ f : PS ≃o PA, f.toEquiv = e := by
  let g := middleEquivOfBotTopEquiv e hb ht
  refine ⟨extendOrderIso g, ?_⟩
  apply Equiv.ext
  intro H
  by_cases hbH : H = ⊥
  · subst hbH
    change extendToFun g ⊥ = e ⊥
    rw [extendToFun_bot, hb]
  by_cases htH : H = ⊤
  · subst htH
    change extendToFun g ⊤ = e ⊤
    rw [extendToFun_top, ht]
  · change extendToFun g H = e H
    rw [extendToFun_mid g H hbH htH]
    rfl

noncomputable def midEquivToFinEquiv : (MS ≃ MA) ≃ (Fin 4 ≃ Fin 4) where
  toFun := fun f => midSEquivFin.symm.trans (f.trans midAEquivFin)
  invFun := fun g => midSEquivFin.trans (g.trans midAEquivFin.symm)
  left_inv := by
    intro f
    apply Equiv.ext
    intro H
    simp
  right_inv := by
    intro g
    apply Equiv.ext
    intro i
    simp

lemma card_fin4_equiv : Nat.card (Fin 4 ≃ Fin 4) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Equiv.refl (Fin 4))]
  norm_num

lemma orderIso_count : Nat.card (PS ≃o PA) = 24 := by
  rw [Nat.card_congr orderIsoEquivMid]
  rw [Nat.card_congr midEquivToFinEquiv]
  exact card_fin4_equiv

lemma S3_not_comm : ¬ (∀ x y : S3, x * y = y * x) := by
  intro h
  exact (by decide : sw01 * sw02 ≠ sw02 * sw01) (h sw01 sw02)

theorem main :
    (∀ H : PS, H = ⊥ ∨ H = s01 ∨ H = s02 ∨ H = s12 ∨ H = sA3 ∨ H = ⊤) ∧
    (Nat.card s01 = 2 ∧ Nat.card s02 = 2 ∧ Nat.card s12 = 2 ∧ Nat.card sA3 = 3) ∧
    (s01 ≠ ⊥ ∧ s02 ≠ ⊥ ∧ s12 ≠ ⊥ ∧ sA3 ≠ ⊥ ∧
     s01 ≠ ⊤ ∧ s02 ≠ ⊤ ∧ s12 ≠ ⊤ ∧ sA3 ≠ ⊤ ∧
     s01 ≠ s02 ∧ s01 ≠ s12 ∧ s02 ≠ s12 ∧
     s01 ≠ sA3 ∧ s02 ≠ sA3 ∧ s12 ≠ sA3) ∧
    (∀ K : PA, K = ⊥ ∨ K = a10 ∨ K = a01 ∨ K = a11 ∨ K = a12 ∨ K = ⊤) ∧
    (Nat.card a10 = 3 ∧ Nat.card a01 = 3 ∧ Nat.card a11 = 3 ∧ Nat.card a12 = 3) ∧
    (a10 ≠ ⊥ ∧ a01 ≠ ⊥ ∧ a11 ≠ ⊥ ∧ a12 ≠ ⊥ ∧
     a10 ≠ ⊤ ∧ a01 ≠ ⊤ ∧ a11 ≠ ⊤ ∧ a12 ≠ ⊤ ∧
     a10 ≠ a01 ∧ a10 ≠ a11 ∧ a10 ≠ a12 ∧
     a01 ≠ a11 ∧ a01 ≠ a12 ∧ a11 ≠ a12) ∧
    (∀ H : PS, ⊥ ≤ H ∧ H ≤ ⊤) ∧
    (∀ K : PA, ⊥ ≤ K ∧ K ≤ ⊤) ∧
    (∀ H : PS, H ≠ ⊥ → H ≠ ⊤ → (Nat.card H).Prime) ∧
    (∀ K : PA, K ≠ ⊥ → K ≠ ⊤ → (Nat.card K).Prime) ∧
    (∀ H K : PS, H ≠ ⊥ → H ≠ ⊤ → K ≠ ⊥ → K ≠ ⊤ → H ≠ K →
      H ⊓ K = ⊥ ∧ ¬ H ≤ K ∧ ¬ K ≤ H) ∧
    (∀ H K : PA, H ≠ ⊥ → H ≠ ⊤ → K ≠ ⊥ → K ≠ ⊤ → H ≠ K →
      H ⊓ K = ⊥ ∧ ¬ H ≤ K ∧ ¬ K ≤ H) ∧
    Nat.card MS = 4 ∧ Nat.card MA = 4 ∧
    (∀ e : PS ≃ PA, e ⊥ = ⊥ → e ⊤ = ⊤ → ∃ f : PS ≃o PA, f.toEquiv = e) ∧
    Nat.card (PS ≃o PA) = 24 ∧
    ¬ (∀ x y : S3, x * y = y * x) ∧
    (∀ x y : C3C3, x + y = y + x) := by
  refine ⟨S3_subgroup_cases, ⟨card_s01, card_s02, card_s12, card_sA3⟩, by simp,
    C3C3_subgroup_cases, ⟨card_a10, card_a01, card_a11, card_a12⟩, by simp,
    ?_, ?_, S3_middle_prime_card, C3C3_middle_prime_card,
    ?_, ?_, midS_card, midA_card, bot_top_equiv_is_orderIso, orderIso_count,
    S3_not_comm, ?_⟩
  · intro H; exact ⟨bot_le, le_top⟩
  · intro H; exact ⟨bot_le, le_top⟩
  · intro H K hbH htH hbK htK hHK
    exact S3_middle_properties hbH htH hbK htK hHK
  · intro H K hbH htH hbK htK hHK
    exact C3C3_middle_properties hbH htH hbK htK hHK
  · intro x y; exact add_comm x y

end Arche.Lessons.EasyPieces.TwoSubgroupLattices
