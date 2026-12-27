import Mathlib
namespace Arche.Lessons.Astra.NilpotentGrpNilpotent1.Wielandt
theorem certificate (G : Type*) [Group G] [Finite G] :
    (Group.IsNilpotent G ↔ commutator G ≤ frattini G) ∧
    (commutator G ≤ frattini G ↔ IsMulCommutative (G ⧸ frattini G)) := by
  refine ⟨?_, Subgroup.Normal.quotient_commutative_iff_commutator_le.symm⟩
  have maxNormal := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3
  constructor
  · intro nil
    simp only [frattini, Order.radical, le_iInf_iff]
    intro M hM
    have : M.Normal := maxNormal.mp nil M hM
    have p : (Nat.card (G ⧸ M)).Prime := M.isCoatom_iff_index_prime.mp hM
    have : Fact (Nat.card (G ⧸ M)).Prime := ⟨p⟩
    have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card rfl
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
      IsCyclic.isMulCommutative
  · intro h
    apply maxNormal.mpr
    intro M hM
    let f := QuotientGroup.mk' (commutator G)
    have ker : f.ker ≤ M := by
      rw [show f.ker = commutator G from QuotientGroup.ker_mk' _]
      exact h.trans (frattini_le_coatom hM)
    have n : (M.map f).Normal := inferInstance
    exact Subgroup.comap_map_eq_self ker ▸ n.comap f
end Arche.Lessons.Astra.NilpotentGrpNilpotent1.Wielandt
