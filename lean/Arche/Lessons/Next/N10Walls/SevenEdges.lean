import Arche.Lessons.Next.N10Walls.ThreeCounts

/-! x.geo.walls.seven-edges.solution, from the theorem of Steinitz (geo.walls.three-counts). -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.SevenEdges
open Polytopes.Shared

/-- Step 1. The numbers `n ≤ 5` and `n = 7` do not occur. -/
lemma excluded {V n F : ℤ} (e : V - n + F = 2) (h1 : V ≤ 2 * F - 4) (h2 : F ≤ 2 * V - 4) :
    n = 6 ∨ 8 ≤ n := by
  have hV : 4 ≤ V := by linarith
  have hF : 4 ≤ F := by linarith
  have six : 6 ≤ n := by linarith
  have seven : n ≠ 7 := by
    rintro rfl
    -- one of the numbers is `4` and the other one is `5`
    rcases (by omega : (V = 4 ∧ F = 5) ∨ (V = 5 ∧ F = 4)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at h2
    · norm_num at h1
  omega

/-- Step 2. All others occur. -/
lemma attained {n : ℤ} (h : n = 6 ∨ 8 ≤ n) :
    ∃ V F : ℤ, V - n + F = 2 ∧ V ≤ 2 * F - 4 ∧ F ≤ 2 * V - 4 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · have : 3 ≤ k := by omega
    exact ⟨k + 1, k + 1, by ring, by linarith, by linarith⟩
  · have : 4 ≤ k := by omega
    exact ⟨k + 1, k + 2, by ring, by linarith, by linarith⟩

/-- x.geo.walls.seven-edges.solution. -/
theorem seven_edges (n : ℤ) :
    (∃ P : Set (Fin 3 → ℝ), IsPolytope P ∧ dim P = 3 ∧ (faceNumber P 1 : ℤ) = n) ↔
      n = 6 ∨ 8 ≤ n := by
  constructor
  · rintro ⟨P, h, d, e⟩
    obtain ⟨h0, h1, h2⟩ := (ThreeCounts.three_counts _ n _).mp ⟨P, h, d, rfl, e, rfl⟩
    exact excluded h0 h1 h2
  · intro hn
    obtain ⟨V, F, h⟩ := attained hn
    obtain ⟨P, h, d, -, e, -⟩ := (ThreeCounts.three_counts V n F).mpr h
    exact ⟨P, h, d, e⟩

end Arche.Lessons.Next.N10Walls.SevenEdges
