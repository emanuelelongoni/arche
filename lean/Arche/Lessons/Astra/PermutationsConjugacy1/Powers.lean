import Arche.Lessons.Permutations.OrderAndCycleType


namespace Arche.Lessons.Astra.PermutationsConjugacy1.Powers

open Equiv Equiv.Perm Arche.Lessons.Permutations.OrderAndCycleType
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem certificate (p : Perm X) :
    (∀ k : ℤ, k.gcd (orderOf p) = 1 →
      (p ^ k).cycleType = p.cycleType ∧ IsConj (p ^ k) p) ∧ IsConj p p⁻¹ := by
  have same (k : ℤ) (hk : k.gcd (orderOf p) = 1) : (p ^ k).cycleType = p.cycleType := by
    by_cases h : p = 1
    · simp [h]
    let r := k % (orderOf p : ℤ)
    have cop : (orderOf p).Coprime r.natAbs := by
      have g : r.gcd (orderOf p) = 1 := by rw [Int.gcd_emod]; exact hk
      simpa [Int.gcd_eq_natAbs_gcd_natAbs, Nat.coprime_iff_gcd_eq_one] using
        (Int.gcd_comm r (orderOf p)).symm.trans g
    -- Powering distributes over the disjoint cycles. Each contributes one unchanged length.
    rw [← zpow_mod_orderOf p k, orderCycleTypePowerDecomposition]
    have unchanged (i : ℕ) (hi : i ∈ p.cycleType) : orderCycleTypeExpandMoved r i = {i} := by
      have hlen := cop.coprime_dvd_left (dvd_of_mem_cycleType hi)
      have hg : orderCycleTypeGcd i r = 1 := by
        simpa [orderCycleTypeGcd, Int.gcd_eq_natAbs_gcd_natAbs] using hlen.gcd_eq_one
      simp [orderCycleTypeExpandMoved, orderCycleTypeBlockLength, orderCycleTypeExpandLength,
        hg, one_lt_of_mem_cycleType hi]
    have eq : p.cycleType.bind (orderCycleTypeExpandMoved r) =
        p.cycleType.bind (fun i => {i}) := Multiset.bind_congr unchanged
    exact eq.trans (by rw [Multiset.bind_singleton, Multiset.map_id'])
  refine ⟨fun k hk => ⟨same k hk, isConj_iff_cycleType_eq.mpr (same k hk)⟩, ?_⟩
  apply isConj_iff_cycleType_eq.mpr
  simpa only [zpow_neg_one] using (same (-1) (by simp)).symm

end Arche.Lessons.Astra.PermutationsConjugacy1.Powers
