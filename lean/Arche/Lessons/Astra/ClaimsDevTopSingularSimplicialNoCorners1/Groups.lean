import Arche.Lessons.SimplicialCohomology.Torus
import Arche.Lessons.Singular.Simplicial
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Groups
open Arche.Lessons.Singular Pairs Chains Space
open Arche.Lessons.SimplicialCohomology Shared TorusProducts TorusHomology BouquetHomology
open Arche.Lessons.Simplicial.Chains (Complex)

def ranks (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty (HAbs ℤ X 0 ≃ₗ[ℤ] ℤ) ∧
  Nonempty (HAbs ℤ X 1 ≃ₗ[ℤ] ℤ × ℤ) ∧
  Nonempty (HAbs ℤ X 2 ≃ₗ[ℤ] ℤ) ∧
  ∀ n, Subsingleton (HAbs ℤ X (n+3))

def Claim := ranks (sp torus) ∧ ranks (sp bouquet)

lemma transport {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}
    (h : TorusHomology.Groups K) : ranks (sp K) := by
  let e (n : ℕ) : HAbs ℤ (sp K) n ≃ₗ[ℤ] (chains ℤ K).H n :=
    (Simplicial.partA_abs (R := ℤ) K n).choose.symm.trans (bridge ℤ K n)
  refine ⟨⟨(e 0).trans h.zero.some⟩,⟨(e 1).trans h.one.some⟩,
    ⟨(e 2).trans h.two.some⟩,fun n => ?_⟩
  have := h.high n
  exact (e (n+3)).injective.subsingleton

theorem homology : Claim := ⟨transport torus_groups,transport bouquet_groups⟩
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Groups
