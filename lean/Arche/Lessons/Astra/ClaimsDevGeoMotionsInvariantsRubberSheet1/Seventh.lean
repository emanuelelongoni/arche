import Arche.Lessons.Triangles.Routh

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Seventh

open Arche.Lessons.Triangles
open Arche.Lessons.Triangles.Centres (Triangle line)
open Arche.Lessons.Triangles.TriangleArea (area)

/-- A third of the way along the side gives ratio 1:2. -/
private lemma third {X Y : ℂ} (h : X ≠ Y) :
    let Z := X + (Y - X) / 3
    Z ∈ openSegment ℝ X Y ∧ dist X Z / dist Z Y = 1 / 2 := by
  intro Z
  have e : Z = (1/3 : ℝ) • Y + (2/3 : ℝ) • X := by
    simp [Z]; ring
  obtain ⟨inside, twice⟩ := Routh.side_example e
  rw [openSegment_symm] at inside
  rw [dist_comm Y Z, dist_comm Z X] at twice
  have nz : Z ≠ Y := by
    intro he
    rw [he, dist_self] at twice
    exact h (dist_eq_zero.mp (by linarith))
  refine ⟨inside, (div_eq_iff (dist_ne_zero.mpr nz)).mpr ?_⟩
  linarith

/-- The three intersections exist uniquely. Their convex hull has one seventh
the Lebesgue area of the original triangle, in the real plane modeled by ℂ. -/
theorem m10 (A B C : ℂ) (tri : Triangle A B C) :
    let D := B + (C - B) / 3
    let E := C + (A - C) / 3
    let F := A + (B - A) / 3
    (∃! P, P ∈ line A D ∧ P ∈ line B E) ∧
    (∃! Q, Q ∈ line B E ∧ Q ∈ line C F) ∧
    (∃! T, T ∈ line C F ∧ T ∈ line A D) ∧
    ∀ P Q T, P ∈ line A D → P ∈ line B E → Q ∈ line B E → Q ∈ line C F →
      T ∈ line C F → T ∈ line A D → area P Q T = area A B C / 7 ∧ area P Q T ≠ 0 := by
  intro D E F
  obtain ⟨hd, rd⟩ := third tri.rot.ne
  obtain ⟨he, re⟩ := third tri.rot.rot.ne
  obtain ⟨hf, rf⟩ := third tri.ne
  obtain ⟨p, q, t, ratio⟩ := Routh.routh A B C D E F tri (1/2) (1/2) (1/2)
    hd he hf rd re rf
  refine ⟨p, q, t, ?_⟩
  intro P Q T p₁ p₂ q₁ q₂ t₁ t₂
  obtain ⟨a, z⟩ := ratio P Q T p₁ p₂ q₁ q₂ t₁ t₂
  exact ⟨by rw [a]; ring, mt z.mp (by norm_num)⟩

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Seventh
