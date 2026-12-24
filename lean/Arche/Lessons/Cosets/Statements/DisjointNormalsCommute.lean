import Mathlib
import Arche.Lessons.Cosets.NormalCalculus

namespace Arche.Lessons.Cosets.Statements.DisjointNormalsCommute

open Arche.Lessons.Cosets.NormalCalculus (commutatorInBothOfMutuallyNormalized commutatorInBothNormalSubgroups disjointNormalSubgroupsCommute coprimeNormalSubgroupsCommute)

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.disjoint-normals-commute. -/
theorem disjointNormalsCommute (N M : Subgroup G) [N.Normal] [M.Normal] :
    (∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M) ∧
    (N ⊓ M = ⊥ → ∀ n ∈ N, ∀ m ∈ M, Commute n m) ∧
    (∀ [Finite N] [Finite M], (Nat.card N).Coprime (Nat.card M) →
      ∀ n ∈ N, ∀ m ∈ M, Commute n m) := by
  exact ⟨fun _ hn _ hm => commutatorInBothNormalSubgroups N M hn hm,
    fun h _ hn _ hm => disjointNormalSubgroupsCommute N M h hn hm,
    (fun [Finite N] [Finite M] h _ hn _ hm => coprimeNormalSubgroupsCommute N M h hn hm)⟩

end Arche.Lessons.Cosets.Statements.DisjointNormalsCommute
