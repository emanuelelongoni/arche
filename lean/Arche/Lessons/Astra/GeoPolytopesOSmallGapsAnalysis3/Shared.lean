import Arche.Lessons.Polytopes.Sections

/-! The separating plane and the induced map of faces. The ambient space may be larger than the solid. -/

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Shared
noncomputable section
open Set Function
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Sections TwoDescriptions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Orient the normal towards the lone vertex. The plane in the affine span
is the restriction of the level set in the ambient space. -/
def Separates (P : Set W) (v : W) (H : Set W) : Prop :=
  ∃ (u : W →ₗ[ℝ] ℝ) (r : ℝ), H = {x | u x = r} ∧ r < u v ∧
    ∀ w ∈ P.extremePoints ℝ, w ≠ v → u w < r

/-- All the nontrivial faces at the chosen vertex, including the solid itself. -/
def starFaces (P : Set W) (v : W) : Set (Set W) :=
  {G | IsFace P G ∧ v ∈ G ∧ G ≠ {v}}

def rankAt (P : Set W) (v : W) (k : ℕ) : Set (Set W) :=
  {G | IsFace P G ∧ v ∈ G ∧ dim G = k}

/-- The complete face correspondence, with its restrictions to corners and sides. -/
structure Figure (P : Set W) (v : W) (H : Set W) : Prop where
  poly : IsPolytope (P ∩ H)
  inhabited : (P ∩ H).Nonempty
  two : dim (P ∩ H) = 2
  faces : BijOn (· ∩ H) (starFaces P v) {G | IsFace (P ∩ H) G}
  drop : ∀ G ∈ starFaces P v, dim (G ∩ H) + 1 = dim G
  corners : BijOn (· ∩ H) (rankAt P v 1) {G | ∃ x ∈ (P ∩ H).extremePoints ℝ, G = {x}}
  sides : BijOn (· ∩ H) (rankAt P v 2) {G | IsFace (P ∩ H) G ∧ dim G = 1}
  incidence : ∀ e ∈ rankAt P v 1, ∀ F ∈ rankAt P v 2, e ∩ H ⊆ F ∩ H ↔ e ⊆ F

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis3.Shared
