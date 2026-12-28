import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Median
noncomputable section
open Finset

theorem certificate {k : ℕ} (y : Fin (2*k+1) → ℝ) (G : Finset (Fin (2*k+1)))
    (hg : k+1 ≤ G.card) :
    let m : Fin (2*k+1) := ⟨k,by omega⟩
    let ne : G.Nonempty := card_pos.mp (by omega)
    G.inf' ne y ≤ y (Tuple.sort y m) ∧ y (Tuple.sort y m) ≤ G.sup' ne y := by
  intro m ne
  have hit (s : Finset (Fin (2*k+1))) (hs : k+1 ≤ s.card) :
      ∃ i ∈ s, Tuple.sort y i ∈ G := by
    by_contra! h
    have sub : s.map (Tuple.sort y).toEmbedding ⊆ Gᶜ := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_compl.mpr (h i hi)
    have he := card_le_card sub
    rw [card_map, card_compl, Fintype.card_fin] at he
    omega
  obtain ⟨i,hi,hgi⟩ := hit (Iic m) (by rw [Fin.card_Iic]; exact le_rfl)
  obtain ⟨j,hj,hgj⟩ := hit (Ici m) (by rw [Fin.card_Ici]; dsimp [m]; omega)
  exact ⟨(inf'_le y hgi).trans (Tuple.monotone_sort y (mem_Iic.mp hi)),
    (Tuple.monotone_sort y (mem_Ici.mp hj)).trans (le_sup' y hgj)⟩
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Median
