import Mathlib

namespace Arche.Lessons.Cosets.Statements.NormalityIsRelative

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

private def ncD4K : Finset NC4 := {1, ncS}

private def ncD4V : Finset NC4 := {1, ncR ^ 2, ncS, ncR ^ 2 * ncS}

private def ncD4Reflection : Subgroup NC4 := ncCarrierSubgroup ncD4K (by decide) (by decide)

private def ncD4Middle : Subgroup NC4 := ncCarrierSubgroup ncD4V (by decide) (by decide)

private theorem carrierNormal (S : Finset NC4) (one : 1 ∈ S)
    (div : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S)
    (stable : ∀ g x : NC4, x ∈ S → ncConj g x ∈ S) :
    (ncCarrierSubgroup S one div).Normal :=
  ⟨fun x hx g => stable g x hx⟩

/-- Source: grp.cosets.normality-is-relative. -/
theorem normalityIsRelative :
    (∀ N H : Subgroup G, N ≤ H →
      (N.Normal → (N.subgroupOf H).Normal) ∧ (¬ (N.subgroupOf H).Normal → ¬ N.Normal)) ∧
    (∃ K N : Subgroup (DihedralGroup 4), K ≤ N ∧ (K.subgroupOf N).Normal ∧ N.Normal ∧ ¬ K.Normal) := by
  refine ⟨fun N H _ => ⟨fun hn => @Subgroup.normal_subgroupOf _ _ H N hn,
    fun h hn => h (@Subgroup.normal_subgroupOf _ _ H N hn)⟩,
    ncD4Reflection, ncD4Middle, ?_, ?_, carrierNormal _ _ _ (by decide), ?_⟩
  · exact (by decide : ncD4K ⊆ ncD4V)
  · have comm : ∀ x ∈ ncD4V, ∀ y ∈ ncD4V, x * y = y * x := by decide
    constructor
    intro x hx g
    change g.val * x.val * g.val⁻¹ ∈ ncD4K
    rw [comm g.val g.property x.val x.property, mul_inv_cancel_right]
    exact hx
  · intro hn
    exact (by decide : ncConj ncR ncS ∉ ncD4K)
      (hn.conj_mem ncS (by decide : ncS ∈ ncD4K) ncR)

end Arche.Lessons.Cosets.Statements.NormalityIsRelative
