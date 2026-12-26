import Arche.Lessons.Next.N10Incidence.TrianglesExist
import Arche.Lessons.Next.N10Incidence.TrianglesAngles
import Arche.Lessons.Next.N10Incidence.TrianglesSides

/-! `geo.incidence.triangles.proof`: every division of a finite set of points into triangles has
the same number of triangles. Step 1 is in `TrianglesExist`, steps 2 and 3 are in
`TrianglesAngles`, step 4 is in `TrianglesSides`. -/

namespace Arche.Lessons.Next.N10Incidence.Triangles

open SharedA TrianglesSides

open scoped Classical in
/-- `geo.incidence.triangles.proof`. `S` is a finite set of points of the plane `ℂ`, not on one
line, with `n = S.card`, and `h` of its points lie on the boundary of its convex hull. Then `S` has
a division, and each division has `2n - h - 2` triangles with `3n - h - 3` different sides. -/
theorem triangles (S : Finset ℂ) (hS : ¬ Collinear ℝ (S : Set ℂ)) (h : ℕ)
    (hh : h = (S.filter (· ∈ frontier (convexHull ℝ (S : Set ℂ)))).card) :
    (∃ D, IsDivision S D) ∧
    (∀ D, IsDivision S D → (D.card : ℤ) = 2 * S.card - h - 2) ∧
    (∀ D, IsDivision S D → ((sides D).ncard : ℤ) = 3 * S.card - h - 3) := by
  have hb : ∀ D, IsDivision S D → (D.card : ℤ) = 2 * S.card - h - 2 := fun D hD => by
    rw [hh]; exact TrianglesAngles.card_triangles hS hD
  refine ⟨TrianglesExist.exists_division hS, hb, fun D hD => ?_⟩
  -- step 5
  have h1 := hb D hD
  have h2 := count_pairs hS hD
  rw [← hh] at h2
  have h3 : 2 * ((sides D).ncard : ℤ) = 3 * D.card + h := by exact_mod_cast h2
  linarith

end Arche.Lessons.Next.N10Incidence.Triangles
