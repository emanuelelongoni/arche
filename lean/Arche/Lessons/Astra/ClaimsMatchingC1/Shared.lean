import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsMatchingC1.Shared

theorem supported {n : ℕ} (w : Fin n → Fin n → ℝ) (h : ℝ) (hp : 0 < h)
    (hn : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j = h)
    (col : ∀ j, ∑ i, w i j = h) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, 0 < w i (e i) := by
  let t := fun i => Finset.univ.filter (fun j => 0 < w i j)
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    have bound : (s.card : ℝ) * h ≤ ((s.biUnion t).card : ℝ) * h := by
      calc
        _ = ∑ i ∈ s, ∑ j, w i j := by simp [row]
        _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, w i j := by
          refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          exact le_antisymm (le_of_not_gt fun hpos => hj (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)) (hn i j)
        _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, w i j := Finset.sum_comm
        _ ≤ ∑ j ∈ s.biUnion t, ∑ i, w i j := by
          exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ => hn i j
        _ = _ := by simp [col]
    exact_mod_cast le_of_mul_le_mul_right bound hp
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (Finset.mem_filter.mp (hmem i)).2⟩

end Arche.Lessons.Astra.ClaimsMatchingC1.Shared
