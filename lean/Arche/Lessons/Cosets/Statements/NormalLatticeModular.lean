import Mathlib
import Arche.Lessons.Cosets.DedekindLaw
import Arche.Lessons.Cosets.NormalCalculus

namespace Arche.Lessons.Cosets.Statements.NormalLatticeModular

open Arche.Lessons.Cosets.DedekindLaw (permutingProductIsJoin)
open Arche.Lessons.Cosets.NormalCalculus (ncConj ncCarrierSubgroup NC4 ncR ncS ncD4V ncD4Middle ncD4R ncD4V' ncD4Rotation)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

theorem carrierNormal (S : Finset NC4) (one : 1 ∈ S)
    (div : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S)
    (stable : ∀ g x : NC4, x ∈ S → ncConj g x ∈ S) :
    (ncCarrierSubgroup S one div).Normal :=
  ⟨fun x hx g => stable g x hx⟩

/-- Source: grp.cosets.normal-lattice-modular. -/
theorem normalLatticeModular :
    (∀ N M L : Subgroup G, N ≤ L →
      (N : Set G) * (↑(M ⊓ L) : Set G) = ((N : Set G) * (M : Set G)) ∩ L ∧
      ((N : Set G) * (M : Set G) = (M : Set G) * (N : Set G) →
        (↑(N ⊔ M) : Set G) = (N : Set G) * (M : Set G) ∧
        (↑(N ⊔ (M ⊓ L)) : Set G) = (N : Set G) * (↑(M ⊓ L) : Set G) ∧
        N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L)) ∧
    (∀ (N M L : Subgroup G) [N.Normal] [M.Normal] [L.Normal], N ≤ L →
      (N : Set G) * (↑(M ⊓ L) : Set G) = ((N : Set G) * (M : Set G)) ∩ L ∧
      N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L) ∧
    (∃ N M K : Subgroup (DihedralGroup 4), N.Normal ∧ M.Normal ∧ K.Normal ∧
      N ⊓ (M ⊔ K) ≠ (N ⊓ M) ⊔ (N ⊓ K)) := by
  have dedekind (N M L : Subgroup G) (inc : N ≤ L)
      (perm : (N : Set G) * (M : Set G) = (M : Set G) * (N : Set G)) :
      (↑(N ⊔ M) : Set G) = (N : Set G) * (M : Set G) ∧
      (↑(N ⊔ (M ⊓ L)) : Set G) = (N : Set G) * (↑(M ⊓ L) : Set G) ∧
      N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L := by
    have big := permutingProductIsJoin N M perm
    have small : (↑((N ⊔ M) ⊓ L) : Set G) = (N : Set G) * (↑(M ⊓ L) : Set G) := by
      rw [coe_inf, big, mul_inf_assoc N M L inc]
    have eq : N ⊔ (M ⊓ L) = (N ⊔ M) ⊓ L := by
      apply le_antisymm
      · exact sup_le (le_inf le_sup_left inc) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
      · intro x hx
        have h : x ∈ (↑((N ⊔ M) ⊓ L) : Set G) := hx
        rw [small] at h
        obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp h
        exact mul_mem_sup hn hm
    exact ⟨big, eq.symm ▸ small, eq⟩
  refine ⟨fun N M L inc => ⟨mul_inf_assoc N M L inc, dedekind N M L inc⟩,
    fun N M L _ _ _ inc => ⟨mul_inf_assoc N M L inc, (dedekind N M L inc
      (set_mul_normal_comm (N : Set G) M)).2.2⟩, ?_⟩
  let V' := ncCarrierSubgroup ncD4V' (by decide) (by decide)
  have hn : ncD4Rotation.Normal := carrierNormal _ _ _ (by decide)
  have hm : ncD4Middle.Normal := carrierNormal _ _ _ (by decide)
  have hk : V'.Normal := carrierNormal _ _ _ (by decide)
  refine ⟨ncD4Rotation, ncD4Middle, V', hn, hm, hk, ?_⟩
  intro eq
  have coe := congrArg (fun S : Subgroup NC4 => (S : Set NC4)) eq
  let := hm
  let := hk
  let := hn
  simp only [coe_inf, mul_normal] at coe
  have left : ncR ∈ (ncD4R : Set NC4) ∩ ((ncD4V : Set NC4) * (ncD4V' : Set NC4)) := by
    rw [← Finset.coe_mul, ← Finset.coe_inter]
    exact (by decide : ncR ∈ ncD4R ∩ (ncD4V * ncD4V'))
  have right : ncR ∉ ((ncD4R : Set NC4) ∩ (ncD4V : Set NC4)) *
      ((ncD4R : Set NC4) ∩ (ncD4V' : Set NC4)) := by
    rw [← Finset.coe_inter, ← Finset.coe_inter, ← Finset.coe_mul]
    exact (by decide : ncR ∉ (ncD4R ∩ ncD4V) * (ncD4R ∩ ncD4V'))
  exact right (coe ▸ left)

end Arche.Lessons.Cosets.Statements.NormalLatticeModular
