import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.near.limits.distances-alone`, stated in
the problem "No triangle with three different sides".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The claim `m9`: for the largest value `M` of the three distances, at least two of them are `M`. -/
theorem certificate (a b c : ℤ) :
    ∃ M : ℝ, (d a b ≤ M ∧ d b c ≤ M ∧ d a c ≤ M) ∧
      ((d a b = M ∧ d b c = M) ∨ (d a b = M ∧ d a c = M) ∨ (d b c = M ∧ d a c = M)) := by
  have h1 := d_max a c b
  have h2 := d_max b a c
  have h3 := d_max a b c
  rw [d_symm c b] at h1
  rw [d_symm b a] at h2
  rw [le_max_iff] at h1 h2 h3
  rcases le_total (d a b) (d b c) with u | u
  · rcases le_total (d b c) (d a c) with v | v
    · refine ⟨d a c, ⟨u.trans v, v, le_rfl⟩, Or.inr (Or.inr ⟨le_antisymm v ?_, rfl⟩)⟩
      rcases h3 with h | h <;> linarith
    · refine ⟨d b c, ⟨u, le_rfl, v⟩, ?_⟩
      rcases h2 with h | h
      · exact Or.inl ⟨le_antisymm u h, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, le_antisymm v h⟩)
  · rcases le_total (d a b) (d a c) with v | v
    · refine ⟨d a c, ⟨v, u.trans v, le_rfl⟩, Or.inr (Or.inl ⟨le_antisymm v ?_, rfl⟩)⟩
      rcases h3 with h | h <;> linarith
    · refine ⟨d a b, ⟨le_rfl, u, v⟩, ?_⟩
      rcases h1 with h | h
      · exact Or.inr (Or.inl ⟨rfl, le_antisymm v h⟩)
      · exact Or.inl ⟨rfl, le_antisymm u h⟩

end Arche.Developments.DistancesAlone.Claim9
