import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.affine.determined.three-points`: what two marked corners
tell. `line K A B` is the set of the points `A + t(B - A)`.
-/

open PointsWithoutOrigin.Claim4 (line)
open Lessons.First.G1Affine.Frames Shared

/-- The claim `m4`. The second space `Y` may have any dimension; in the claim it is a plane. -/
theorem certificate (K V X W Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [AddCommGroup W] [Module K W] [AddTorsor W Y] (hV : Module.finrank K V = 2)
    -- let `A`, `B` be different points of a plane, and `A'`, `B'` points of the second space
    (A B : X) (hAB : A ≠ B) (A' B' : Y) :
    -- if `P` is on the line `AB`, all affine maps with `A ↦ A'`, `B ↦ B'` agree at `P`
    (∀ P ∈ line K A B, ∀ f g : X → Y, IsAffine K f → f A = A' → f B = B' →
      IsAffine K g → g A = A' → g B = B' → f P = g P) ∧
    -- if `P` is not on this line, then for every `R` there is an affine map with `A ↦ A'`,
    -- `B ↦ B'`, `P ↦ R`
    (∀ P ∉ line K A B, ∀ R : Y, ∃ f : X → Y, IsAffine K f ∧ f A = A' ∧ f B = B' ∧ f P = R) := by
  constructor
  · rintro _ ⟨t, rfl⟩ f g ⟨L, hL⟩ hA hB ⟨M, hM⟩ hA' hB'
    have h1 : L (B -ᵥ A) = B' -ᵥ A' := by
      rw [← hA, ← hB, eq_comm, ← eq_vadd_iff_vsub_eq, ← hL, vsub_vadd]
    have h2 : M (B -ᵥ A) = B' -ᵥ A' := by
      rw [← hA', ← hB', eq_comm, ← eq_vadd_iff_vsub_eq, ← hM, vsub_vadd]
    rw [hL, hM, map_smul, map_smul, h1, h2, hA, hA']
  · intro P hP R
    exact (three_images hV (mt (onOneLine_iff hAB).1 hP) A' B' R).exists

end Arche.Developments.ThreePoints.Claim4
