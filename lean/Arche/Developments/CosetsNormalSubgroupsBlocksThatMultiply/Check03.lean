import Mathlib.GroupTheory.Coset.Basic

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check03

open scoped Pointwise

theorem certificate {G : Type*} [Group G] (H : Subgroup G) (hn : H.Normal)
    (a a' b b' : G) (ha : a • (H : Set G) = a' • (H : Set G))
    (hb : b • (H : Set G) = b' • (H : Set G)) :
    ∃ n ∈ H, ∃ m ∈ H, a' = a*n ∧ b' = b*m ∧
      b⁻¹*n*b ∈ H ∧ n*b = b*(b⁻¹*n*b) ∧
      a'*b' = a*b*((b⁻¹*n*b)*m) ∧ (b⁻¹*n*b)*m ∈ H ∧
      a'*b' ∈ (a*b) • (H : Set G) ∧ (a'*b') • (H : Set G) = (a*b) • (H : Set G) := by
  obtain ⟨n, hn', rfl⟩ := show a' ∈ a • (H : Set G) by rw [ha]; exact mem_own_leftCoset H.toSubmonoid _
  obtain ⟨m, hm, rfl⟩ := show b' ∈ b • (H : Set G) by rw [hb]; exact mem_own_leftCoset H.toSubmonoid _
  have hc : b⁻¹*n*b ∈ H := by simpa using hn.conj_mem n hn' b⁻¹
  have move : n*b = b*(b⁻¹*n*b) := by simp [← mul_assoc]
  have prod : a*n*(b*m) = a*b*((b⁻¹*n*b)*m) := by simp [mul_assoc]
  have h := H.mul_mem hc hm
  have mem : a*n*(b*m) ∈ (a*b) • (H : Set G) := ⟨_, h, prod.symm⟩
  exact ⟨n, hn', m, hm, rfl, rfl, hc, move, prod, h, mem,
    ((leftCoset_eq_iff H).2 ((mem_leftCoset_iff _).1 mem)).symm⟩

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check03
