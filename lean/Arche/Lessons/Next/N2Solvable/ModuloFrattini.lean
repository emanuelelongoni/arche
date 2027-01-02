import Arche.Lessons.Next.N2Solvable.HuppertHiddenFloor

/-!
# Supersolvable modulo the Frattini subgroup
-/

namespace Arche.Lessons.Next.N2Solvable.ModuloFrattini

open Subgroup
open Arche.Lessons.Fusion.Supersolvable (IsSupersolvable)
open HuppertHiddenFloor (prime_index huppertHiddenFloor)

variable {G : Type*} [Group G]

/-- The correspondence: a maximal subgroup `M ≥ N` of `G` gives the maximal subgroup `M/N` of
`G/N`, with the same index. -/
theorem maximal_quotient (N : Subgroup G) [N.Normal] {M : Subgroup G} (hM : IsCoatom M)
    (hNM : N ≤ M) : IsCoatom (M.map (QuotientGroup.mk' N)) ∧
      (M.map (QuotientGroup.mk' N)).index = M.index := by
  have hπ := QuotientGroup.mk'_surjective N
  have hcm : (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = M := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hNM]
  refine ⟨⟨fun h => hM.1 (by rw [← hcm, h, comap_top]), fun B hB => ?_⟩, ?_⟩
  · have h1 : M < B.comap (QuotientGroup.mk' N) := by
      conv_lhs => rw [← hcm]
      exact (comap_lt_comap_of_surjective hπ).2 hB
    rw [← map_comap_eq_self_of_surjective hπ B, hM.2 _ h1, map_top_of_surjective _ hπ]
  · rw [← index_comap_of_surjective _ hπ, hcm]

/-- Certificate for `grp.layers.modulo-frattini.proof` (Huppert). Let `G` be a finite group and
`Φ(G)` the intersection of its maximal subgroups. If `G/Φ(G)` is supersolvable, so is `G`. -/
theorem moduloFrattini (G : Type*) [Group G] [Finite G] (Φ : Subgroup G) [Φ.Normal]
    (hΦ : Φ = ⨅ (M : Subgroup G) (_ : IsCoatom M), M) (h : IsSupersolvable (G ⧸ Φ)) :
    IsSupersolvable G := by
  -- Step 1. Every maximal subgroup has prime index.
  have step1 (M : Subgroup G) (hM : IsCoatom M) : M.index.Prime := by
    have hle : Φ ≤ M := hΦ ▸ iInf₂_le M hM
    obtain ⟨h1, h2⟩ := maximal_quotient Φ hM hle
    rw [← h2]
    exact prime_index h _ h1
  -- Step 2. Huppert's theorem.
  exact (huppertHiddenFloor G).1 step1

/-- The same with Mathlib's Frattini subgroup, which is normal. -/
theorem moduloFrattini' (G : Type*) [Group G] [Finite G]
    (h : IsSupersolvable (G ⧸ frattini G)) : IsSupersolvable G :=
  moduloFrattini G (frattini G) rfl h

end Arche.Lessons.Next.N2Solvable.ModuloFrattini
