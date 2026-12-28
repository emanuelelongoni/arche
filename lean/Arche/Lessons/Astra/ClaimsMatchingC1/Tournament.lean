import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsMatchingC1.Tournament

/-- Only the opponents of a team and the fact that each game has a winner are needed. -/
theorem tournament (n : ℕ)
    (opp : Fin (2*n-1) → Fin (2*n) → Fin (2*n))
    (won : Fin (2*n-1) → Finset (Fin (2*n)))
    (once : ∀ t, Function.Injective (fun d => opp d t))
    (result : ∀ d t, t ∈ won d ∨ opp d t ∈ won d) :
    ∃ f : Fin (2*n-1) → Fin (2*n), Function.Injective f ∧ ∀ d, f d ∈ won d := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' won).mp
  intro s
  by_cases h : ∀ t, t ∈ s.biUnion won
  · rw [Finset.eq_univ_of_forall h, Finset.card_univ, Fintype.card_fin]
    exact (Finset.card_le_univ s).trans (by simp)
  push Not at h
  obtain ⟨t, ht⟩ := h
  rw [← Finset.card_image_of_injective s (once t)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_biUnion.mpr ⟨d, hd, (result d t).resolve_left
    (fun hw => ht (Finset.mem_biUnion.mpr ⟨d, hd, hw⟩))⟩

end Arche.Lessons.Astra.ClaimsMatchingC1.Tournament
