import Mathlib

/-! Certificate of `dev.grp.nilpotent.finite.orders-that-multiply/one-witness`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.OrdersThatMultiply

universe u

theorem not_nilpotent_of_self_normalizing_subgroup
    (G : Type u) [Group G] [Finite G] (H : Subgroup G)
    (hne : H ≠ ⊤) (hN : Subgroup.normalizer H = H) :
    ¬ Group.IsNilpotent G := by
  intro hG
  have : Group.IsNilpotent G := hG
  have hnc : NormalizerCondition G := Group.normalizerCondition_of_isNilpotent (G := G)
  exact hne ((normalizerCondition_iff_only_full_group_self_normalizing (G := G)).mp hnc H hN)

theorem not_nilpotent_of_maximal_not_normal
    (G : Type u) [Group G] [Finite G] (H : Subgroup G)
    (hmax : IsCoatom H) (hnorm : ¬ H.Normal) :
    ¬ Group.IsNilpotent G := by
  intro hG
  have hnormal : ∀ H : Subgroup G, IsCoatom H → H.Normal :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 rfl rfl |>.mp hG
  exact hnorm (hnormal H hmax)

theorem not_nilpotent_of_noncommuting_orders_two_three
    (G : Type u) [Group G] [Finite G] (x y : G)
    (hx : orderOf x = 2) (hy : orderOf y = 3) (hcomm : ¬ Commute x y) :
    ¬ Group.IsNilpotent G := by
  intro hG
  have : Group.IsNilpotent G := hG
  have hcop : (orderOf x).Coprime (orderOf y) := by
    rw [hx, hy]
    norm_num
  exact hcomm (Group.IsNilpotent.commute_of_orderOf_coprime (G := G) hcop)

theorem nilpotent_proper_subgroup_ne_normalizer
    (G : Type u) [Group G] [Finite G] (H : Subgroup G)
    (hG : Group.IsNilpotent G) (hne : H ≠ ⊤) :
    Subgroup.normalizer H ≠ H := by
  have : Group.IsNilpotent G := hG
  have hnc : NormalizerCondition G := Group.normalizerCondition_of_isNilpotent (G := G)
  intro hN
  exact hne ((normalizerCondition_iff_only_full_group_self_normalizing (G := G)).mp hnc H hN)

theorem dihedral4_nilpotent : Group.IsNilpotent (DihedralGroup 4) := by
  have h2 : IsPGroup 2 (DihedralGroup 4) := by
    rw [IsPGroup.iff_card]
    refine ⟨3, ?_⟩
    rw [DihedralGroup.nat_card]
    norm_num
  exact h2.isNilpotent

lemma dihedral4_conj_sr_zero :
    (DihedralGroup.r (1 : ZMod 4)) * (DihedralGroup.sr (0 : ZMod 4)) *
      (DihedralGroup.r (1 : ZMod 4))⁻¹ = DihedralGroup.sr (2 : ZMod 4) := by
  simp [DihedralGroup.inv_r]
  decide

lemma dihedral4_sr_two_not_mem :
    (DihedralGroup.sr (2 : ZMod 4)) ∉
      Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)) := by
  rw [Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  have hmod : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by
    have h0 : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by norm_num)
    have hlt : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by norm_num)
    omega
  have hz : (DihedralGroup.sr (0 : ZMod 4)) ^ k =
      (DihedralGroup.sr (0 : ZMod 4)) ^ (k % (2 : ℤ)) := by
    exact zpow_eq_zpow_emod (x := (DihedralGroup.sr (0 : ZMod 4))) k
      (by simp [pow_two])
  rw [hz] at hk
  rcases hmod with h | h
  · rw [h] at hk
    simp at hk
    cases hk
  · rw [h] at hk
    simp at hk
    injection hk with h02
    norm_num at h02

lemma dihedral4_refl_subgroup_not_normal :
    ¬ (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4))).Normal := by
  intro hN
  have hmem : (DihedralGroup.r (1 : ZMod 4)) * (DihedralGroup.sr (0 : ZMod 4)) *
      (DihedralGroup.r (1 : ZMod 4))⁻¹ ∈
      Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)) :=
    hN.conj_mem (DihedralGroup.sr (0 : ZMod 4)) (Subgroup.mem_zpowers _)
      (DihedralGroup.r (1 : ZMod 4))
  rw [dihedral4_conj_sr_zero] at hmem
  exact dihedral4_sr_two_not_mem hmem

theorem nonnormal_subgroup_not_a_witness :
    ∃ G : Type, ∃ _ : Group G, ∃ _ : Finite G,
      Group.IsNilpotent G ∧ Nat.card G = 8 ∧
        ∃ H : Subgroup G, ¬ H.Normal := by
  refine ⟨DihedralGroup 4, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact dihedral4_nilpotent
  · rw [DihedralGroup.nat_card]
  · exact ⟨Subgroup.zpowers (DihedralGroup.sr (0 : ZMod 4)),
      dihedral4_refl_subgroup_not_normal⟩

theorem main :
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      H ≠ ⊤ → Subgroup.normalizer H = H → ¬ Group.IsNilpotent G) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      IsCoatom H → ¬ H.Normal → ¬ Group.IsNilpotent G) ∧
    (∀ (G : Type u) [Group G] [Finite G] (x y : G),
      orderOf x = 2 → orderOf y = 3 → ¬ Commute x y → ¬ Group.IsNilpotent G) ∧
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G),
      Group.IsNilpotent G → H ≠ ⊤ → Subgroup.normalizer H ≠ H) ∧
    (∃ G : Type, ∃ _ : Group G, ∃ _ : Finite G,
      Group.IsNilpotent G ∧ Nat.card G = 8 ∧
        ∃ H : Subgroup G, ¬ H.Normal) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_nilpotent_of_self_normalizing_subgroup
  · exact not_nilpotent_of_maximal_not_normal
  · exact not_nilpotent_of_noncommuting_orders_two_three
  · exact nilpotent_proper_subgroup_ne_normalizer
  · exact nonnormal_subgroup_not_a_witness

end Arche.Lessons.EasyPieces.OrdersThatMultiply