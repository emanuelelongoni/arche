import Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Arche.Lessons.Astra.SeriesCompositionSeries1.Largest

open Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms

variable {G : Type*} [Group G]

theorem largest [Finite G] (N : Subgroup G) (hN : N.Normal) (hp : N ≠ ⊤) :
    ∃ (M : Subgroup G) (_ : M.Normal), N ≤ M ∧ IsMaximalNormal M ∧ IsSimpleGroup (G ⧸ M) := by
  let family := {K : Subgroup G | K.Normal ∧ N ≤ K ∧ K ≠ ⊤}
  obtain ⟨M, ⟨hn, inc, proper⟩, maxOrder⟩ :=
    Set.exists_max_image family (fun K => Nat.card K) (Set.toFinite _) ⟨N, hN, le_rfl, hp⟩
  have maximal : IsMaximalNormal M := by
    refine ⟨hn, proper, ?_⟩
    rintro ⟨K, hK, above, below⟩
    exact (Subgroup.card_lt_of_lt above).not_ge
      (maxOrder K ⟨hK, inc.trans above.le, below.ne⟩)
  exact ⟨M, hn, inc, maximal, (maximal_normal_subgroups.1 M).mp maximal⟩

/-- A simple abelian quotient would have prime order p, but every rational is p-divisible. -/
theorem rationals (M : Subgroup (Multiplicative ℚ)) : ¬ IsMaximalNormal M := by
  intro h
  have simple := (maximal_normal_subgroups.1 M).mp h
  let p := Nat.card (Multiplicative ℚ ⧸ M)
  have hp : (p : ℚ) ≠ 0 := by
    exact_mod_cast (CommGroup.is_simple_iff_prime_card.mp simple).ne_zero
  apply h.2.1
  apply top_unique
  intro x _
  let y := Multiplicative.ofAdd (x.toAdd / (p : ℚ))
  have hy : y ^ p = x := by
    change p • (x.toAdd / (p : ℚ)) = x.toAdd
    rw [nsmul_eq_mul]
    field_simp
  rw [← hy]
  exact M.pow_index_mem y

theorem certificate (G : Type*) [Group G] [Finite G] :
    (∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
      ∃ (M : Subgroup G) (_ : M.Normal), N ≤ M ∧ IsMaximalNormal M ∧ IsSimpleGroup (G ⧸ M)) ∧
    (Nontrivial G → ∃ (M : Subgroup G) (_ : M.Normal), IsMaximalNormal M ∧ IsSimpleGroup (G ⧸ M)) ∧
    Nontrivial (Multiplicative ℚ) ∧
    (∀ M : Subgroup (Multiplicative ℚ), ¬ IsMaximalNormal M) := by
  refine ⟨largest, fun _ => ?_, inferInstance, rationals⟩
  obtain ⟨M, hn, _, hM, simple⟩ := largest (⊥ : Subgroup G) inferInstance bot_ne_top
  exact ⟨M, hn, hM, simple⟩

end Arche.Lessons.Astra.SeriesCompositionSeries1.Largest
