import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalLatticeModular

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private def ncConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹

private def ncCarrierSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (step : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun x hx y hy => step x hx y hy)

private abbrev NC4 := DihedralGroup 4

private def ncR : NC4 := .r 1

private def ncS : NC4 := .sr 0

private def ncD4V : Finset NC4 := {1, ncR ^ 2, ncS, ncR ^ 2 * ncS}

private def ncD4Middle : Subgroup NC4 := ncCarrierSubgroup ncD4V (by decide) (by decide)

private def ncD4R : Finset NC4 := {1, ncR, ncR ^ 2, ncR ^ 3}

private def ncD4V' : Finset NC4 := {1, ncR ^ 2, ncR * ncS, ncR ^ 3 * ncS}

private def ncD4Rotation : Subgroup NC4 := ncCarrierSubgroup ncD4R (by decide) (by decide)

private theorem carrierNormal (S : Finset NC4) (one : 1 ∈ S)
    (div : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S)
    (stable : ∀ g x : NC4, x ∈ S → ncConj g x ∈ S) :
    (ncCarrierSubgroup S one div).Normal :=
  ⟨fun x hx g => stable g x hx⟩

private theorem permutingProductIsJoin (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) := by
  let S := (H : Set G) * (K : Set G)
  have one : (1 : G) ∈ S := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, one_mul _⟩
  have div x (hx : x ∈ S) y (hy : y ∈ S) : x * y⁻¹ ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hy
    have swap : (b * d⁻¹) * c⁻¹ ∈ S := by
      change (b * d⁻¹) * c⁻¹ ∈ (H : Set G) * (K : Set G)
      rw [permute]
      exact Set.mem_mul.mpr ⟨b * d⁻¹, K.mul_mem hb (K.inv_mem hd), c⁻¹, H.inv_mem hc, rfl⟩
    obtain ⟨u, hu, v, hv, eq⟩ := Set.mem_mul.mp swap
    exact Set.mem_mul.mpr ⟨a * u, H.mul_mem ha hu, v, hv,
      by rw [mul_assoc, eq, mul_inv_rev]; group⟩
  let J := Subgroup.ofDiv S ⟨1, one⟩ div
  have both : H ⊔ K ≤ J := sup_le
    (fun x hx => Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩)
    (fun x hx => Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩)
  have sub : J ≤ H ⊔ K := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact mul_mem_sup ha hb
  exact congrArg (fun T : Subgroup G => (T : Set G)) (le_antisymm both sub)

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
