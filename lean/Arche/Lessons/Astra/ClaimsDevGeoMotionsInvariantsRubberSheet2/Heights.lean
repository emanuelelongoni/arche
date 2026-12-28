import Arche.Developments.ThreePoints.Claim6
import Arche.Drills.Items.ThreePoints
import Mathlib.Geometry.Euclidean.Projection

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Heights
open Arche.Drills.Items.ThreePoints
open Arche.Lessons.First.G1Affine.Group
open Arche.Developments.PointsWithoutOrigin.Claim4 (line)
open Arche.Developments.ThreePoints.Shared (image_line)
open EuclideanGeometry AffineSubspace

def height (A B C : E) : Set E := {P | inner ℝ (P - A) (C - B) = 0}

/-- The vertex is on the mirror that exchanges the other two corners,
and the altitude is precisely that mirror. -/
def Mirror (A B C : E) : Prop :=
  A ∈ perpBisector B C ∧ ∀ P, P ∈ perpBisector B C ↔ P ∈ height A B C

private theorem mirror_of_eq {A B C : E} (h : dist A B = dist A C) : Mirror A B C := by
  have ha := mem_perpBisector_iff_dist_eq.mpr h
  refine ⟨ha, fun P => ?_⟩
  rw [mem_perpBisector_iff_inner_eq_zero]
  rw [mem_perpBisector_iff_inner_eq_zero] at ha
  simp only [vsub_eq_sub] at ha ⊢
  change _ ↔ inner ℝ (P - A) (C - B) = 0
  rw [show P - A = (P - midpoint ℝ B C) - (A - midpoint ℝ B C) by abel,
    inner_sub_left _ (A - midpoint ℝ B C), ha, sub_zero]

def KeepsRight (g : Aff ℝ E) : Prop :=
  ∀ P Q R : E, inner ℝ (P - Q) (R - Q) = 0 →
    inner ℝ (g.1 P - g.1 Q) (g.1 R - g.1 Q) = 0

private theorem carry_eq (g : Aff ℝ E) (hg : KeepsRight g) {A B C : E}
    (h : dist A B = dist A C) : dist (g.1 A) (g.1 B) = dist (g.1 A) (g.1 C) := by
  have key (X Y Z : E) : dist X Y = dist X Z ↔
      inner ℝ (X - midpoint ℝ Y Z) (Z - midpoint ℝ Y Z) = 0 := by
    rw [← mem_perpBisector_iff_dist_eq, mem_perpBisector_iff_inner_eq_zero]
    simp only [vsub_eq_sub]
    rw [show Z - midpoint ℝ Y Z = (1 / 2 : ℝ) • (Z - Y) by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module, real_inner_smul_right]
    simp
  have mid : g.1 (midpoint ℝ B C) = midpoint ℝ (g.1 B) (g.1 C) := by
    obtain ⟨F, hF⟩ := isAffine_iff_exists.1 g.2
    rw [← hF, F.map_midpoint]
  rw [key, ← mid]
  exact hg _ _ _ ((key A B C).mp h)

theorem heights_fault :
    (∀ A B C : E, Tri A B C → EqualSides A B C →
      Mirror A B C ∧ Mirror B C A ∧ Mirror C A B ∧ AltitudesMeet A B C) ∧
    (∀ A B C X Y Z : E, Tri A B C → Tri X Y Z →
      ∃! g : Aff ℝ E, g.1 A = X ∧ g.1 B = Y ∧ g.1 C = Z) ∧
    (∀ g : Aff ℝ E, (∀ A B : E, A ≠ B → g.1 A ≠ g.1 B ∧
      g.1 '' line ℝ A B = line ℝ (g.1 A) (g.1 B)) ∧
      ∀ (L M N : Set E) (P : E), P ∈ L → P ∈ M → P ∈ N →
        g.1 P ∈ g.1 '' L ∧ g.1 P ∈ g.1 '' M ∧ g.1 P ∈ g.1 '' N) ∧
    (∃ (A B C H : E) (g : Aff ℝ E), Tri A B C ∧ EqualSides A B C ∧
      OnAltitudes A B C H ∧ ¬ OnAltitudes (g.1 A) (g.1 B) (g.1 C) (g.1 H) ∧
      g.1 '' height B C A ≠ height (g.1 B) (g.1 C) (g.1 A)) ∧
    (∀ A B C : E, Tri A B C → AltitudesMeet A B C) ∧
    (∃ X Y Z : E, Tri X Y Z ∧ ∀ A B C : E, EqualSides A B C →
      ¬ ∃ g : Aff ℝ E, KeepsRight g ∧ g.1 A = X ∧ g.1 B = Y ∧ g.1 C = Z) := by
  obtain ⟨_, _, _, ⟨⟨A, B, C, H, g, ht, he, hh, hn, hb, hbad⟩, meet⟩,
    ⟨angles, _, fail⟩, _⟩ := which_carry_over
  refine ⟨?_, fun _ _ _ _ _ _ h k => existsUnique_aff hasDim_E h k, ?_,
    ⟨A, B, C, H, g, ht, he, hh, hn, ?_⟩, meet, ?_⟩
  · rintro X Y Z h ⟨u, v⟩
    exact ⟨mirror_of_eq (by rw [u, v, dist_comm Z X]),
      mirror_of_eq (by rw [← u, dist_comm X Y]),
      mirror_of_eq (by rw [← v, dist_comm Y Z]), meet X Y Z h⟩
  · intro f
    exact ⟨fun X Y h => ⟨f.1.injective.ne h, image_line f.2 X Y⟩,
      fun L M N P l m n => ⟨⟨P, l, rfl⟩, ⟨P, m, rfl⟩, ⟨P, n, rfl⟩⟩⟩
  · intro e
    have mem : g.1 H ∈ g.1 '' height B C A := ⟨H, hb, rfl⟩
    rw [e] at mem
    exact hbad mem
  · push Not at fail
    obtain ⟨X, Y, Z, tr, ne⟩ := fail
    refine ⟨X, Y, Z, tr, ?_⟩
    rintro U V W ⟨u, v⟩ ⟨f, hf, rfl, rfl, rfl⟩
    apply ne
    apply angles _ _ _ tr
    constructor
    · rw [dist_comm (f.1 U) (f.1 V)]
      exact carry_eq f hf (by rw [dist_comm V U, u])
    · rw [dist_comm (f.1 V) (f.1 W)]
      exact carry_eq f hf (by rw [dist_comm W V, v])

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Heights
