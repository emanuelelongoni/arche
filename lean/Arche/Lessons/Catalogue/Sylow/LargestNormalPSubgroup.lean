import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! The intersection of the Sylow `p`-subgroups is the largest normal `p`-subgroup. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.LargestNormalPSubgroup

open Subgroup Pointwise

variable {G : Type*} [Group G] {p : ℕ}

/-- A normal `p`-subgroup `N` lies in every Sylow `p`-subgroup `P`: the product `N P` is a
`p`-subgroup that contains `P`, so it is `P`. -/
lemma absorb (N : Subgroup G) (hn : N.Normal) (hN : IsPGroup p N) (P : Sylow p G) :
    N ≤ P.toSubgroup := by
  have h1 : IsPGroup p (N ⊔ P.toSubgroup : Subgroup G) := hN.to_sup_of_normal_left P.isPGroup
  have h2 : N ⊔ P.toSubgroup = P.toSubgroup := P.maximal_isPGroup.eq_of_ge h1 le_sup_right
  exact h2 ▸ le_sup_left

/-- Atom: `grp.sylow.p-core.proof-absorb-and-intersect`. Every normal `p`-subgroup lies in every
Sylow `p`-subgroup, and the intersection of the Sylow `p`-subgroups is the largest normal
`p`-subgroup. -/
theorem core [Finite G] (_hp : p.Prime) :
    -- (a)
    (∀ N : Subgroup G, N.Normal → IsPGroup p N → ∀ P : Sylow p G, N ≤ P.toSubgroup) ∧
    -- (b)
    (⨅ P : Sylow p G, P.toSubgroup).Normal ∧ IsPGroup p (⨅ P : Sylow p G, P.toSubgroup : Subgroup G) ∧
    (∀ N : Subgroup G, N.Normal → IsPGroup p N → N ≤ ⨅ P : Sylow p G, P.toSubgroup) ∧
    IsGreatest {N : Subgroup G | N.Normal ∧ IsPGroup p N} (⨅ P : Sylow p G, P.toSubgroup) := by
  have ha : ∀ N : Subgroup G, N.Normal → IsPGroup p N → ∀ P : Sylow p G, N ≤ P.toSubgroup :=
    absorb
  have hb : ∀ N : Subgroup G, N.Normal → IsPGroup p N → N ≤ ⨅ P : Sylow p G, P.toSubgroup :=
    fun N hn hN => le_iInf (ha N hn hN)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p G))
  have hpg : IsPGroup p (⨅ P : Sylow p G, P.toSubgroup : Subgroup G) :=
    P₀.isPGroup.to_le (iInf_le _ P₀)
  have hnormal : (⨅ P : Sylow p G, P.toSubgroup).Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [mem_iInf] at hx ⊢
    intro Q
    -- `Q` is `g P g⁻¹` for the Sylow subgroup `P = g⁻¹ Q g`
    have h1 : MulAut.conj g • x ∈ MulAut.conj g • (g⁻¹ • Q).toSubgroup :=
      smul_mem_pointwise_smul _ _ _ (hx (g⁻¹ • Q))
    rwa [← Sylow.coe_subgroup_smul, smul_inv_smul] at h1
  exact ⟨ha, hnormal, hpg, hb, ⟨hnormal, hpg⟩, fun N hN => hb N hN.1 hN.2⟩

end Arche.Lessons.Catalogue.Sylow.LargestNormalPSubgroup
