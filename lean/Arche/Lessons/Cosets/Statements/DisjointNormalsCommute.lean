import Mathlib

namespace Arche.Lessons.Cosets.Statements.DisjointNormalsCommute

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem commutatorInBothOfMutuallyNormalized (N M : Subgroup G)
    {n m : G} (hn : n ∈ N) (hm : m ∈ M)
    (intoN : m * n⁻¹ * m⁻¹ ∈ N) (intoM : n * m * n⁻¹ ∈ M) :
    n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M := by
  refine ⟨?_, M.mul_mem intoM (M.inv_mem hm)⟩
  change n * m * n⁻¹ * m⁻¹ ∈ N
  have mem := N.mul_mem hn intoN
  simpa only [mul_assoc] using mem

private theorem commutatorInBothNormalSubgroups (N M : Subgroup G) [nNormal : N.Normal] [mNormal : M.Normal]
    {n m : G} (hn : n ∈ N) (hm : m ∈ M) :
    n * m * n⁻¹ * m⁻¹ ∈ N ⊓ M :=
  commutatorInBothOfMutuallyNormalized N M hn hm
    (nNormal.conj_mem n⁻¹ (N.inv_mem hn) m) (mNormal.conj_mem m hm n)

private theorem disjointNormalSubgroupsCommute (N M : Subgroup G) [nNormal : N.Normal] [mNormal : M.Normal]
    (meet : N ⊓ M = ⊥) {n m : G} (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  have inside := commutatorInBothNormalSubgroups N M hn hm
  rw [meet, mem_bot] at inside
  change n * m = m * n
  exact (by
    calc
      n * m = (n * m * n⁻¹ * m⁻¹) * m * n := by group
      _ = m * n := by rw [inside, one_mul])

private theorem coprimeNormalSubgroupsCommute (N M : Subgroup G) [Finite N] [Finite M] [nNormal : N.Normal] [mNormal : M.Normal]
    (co : (Nat.card N).Coprime (Nat.card M)) {n m : G} (hn : n ∈ N) (hm : m ∈ M) : Commute n m := by
  have nDiv := card_dvd_of_le (inf_le_left : N ⊓ M ≤ N)
  have mDiv := card_dvd_of_le (inf_le_right : N ⊓ M ≤ M)
  have orderOne := Nat.dvd_one.mp (co.gcd_eq_one ▸ Nat.dvd_gcd nDiv mDiv)
  exact disjointNormalSubgroupsCommute N M (card_eq_one.mp orderOne) hn hm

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
