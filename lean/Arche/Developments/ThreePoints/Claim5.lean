import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim5

/-!
Certificate for the claim `m5` of `dev.geo.affine.determined.three-points`: the fourth corner.
The point `B + C - A` is the average of `A`, `B`, `C` with the weights `-1, 1, 1`, that is, the
point `C + (B - A)`.
-/

open PointsWithoutOrigin.Claim2 (average)
open PointsWithoutOrigin.Claim4 (OnOneLine IsTriple triple_iff)
open Lessons.First.G1Affine.Frames Shared

section
variable {V X : Type*} [AddCommGroup V] [AddTorsor V X]

/-- The point `B + C - A`. -/
def fourth (A B C : X) : X := (B -ᵥ A) +ᵥ C

end

/-- An affine map sends `B + C - A` to `f(B) + f(C) - f(A)`. -/
theorem map_fourth {K V W X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [AddCommGroup W] [Module K W] [AddTorsor W Y] {f : X → Y} (hf : IsAffine K f) (A B C : X) :
    f (fourth A B C) = fourth (f A) (f B) (f C) := by
  obtain ⟨L, hL⟩ := hf
  have h : L (B -ᵥ A) = f B -ᵥ f A := by rw [eq_comm, ← eq_vadd_iff_vsub_eq, ← hL, vsub_vadd]
  rw [fourth, hL, h, fourth]

/-- The claim `m5`. -/
theorem certificate (K V X W Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    [AddCommGroup W] [Module K W] [AddTorsor W Y] :
    -- `B + C - A` is the average with the weights `-1, 1, 1`, from any origin
    (∀ A B C O : X, fourth A B C = average ![-1, 1, (1 : K)] ![A, B, C] O) ∧
    -- if `f` is affine, then `f(B + C - A) = f(B) + f(C) - f(A)`
    (∀ f : X → Y, IsAffine K f → ∀ A B C : X,
      f (fourth A B C) = fourth (f A) (f B) (f C)) ∧
    -- let `A`, `B`, `C` be points of a plane that are not on one line, and `D = B + C - A`; for any
    -- points `A'`, `B'`, `C'`, `D'` there is an affine map with `A ↦ A'`, `B ↦ B'`, `C ↦ C'`,
    -- `D ↦ D'` if and only if `D' = B' + C' - A'`
    (Module.finrank K V = 2 → ∀ A B C D : X, ¬ OnOneLine K A B C → D = fourth A B C →
      ∀ A' B' C' D' : Y,
        (∃ f : X → Y, IsAffine K f ∧ f A = A' ∧ f B = B' ∧ f C = C' ∧ f D = D') ↔
          D' = fourth A' B' C') := by
  refine ⟨fun A B C O => ?_, fun f hf => map_fourth hf, ?_⟩
  · have h : IsTriple A B C (fourth A B C) (-1 : K) 1 1 :=
      triple_iff.2 ⟨by ring, by rw [fourth, vadd_vsub_assoc, one_smul, one_smul]⟩
    exact h.2 O
  · rintro hV A B C _ h rfl A' B' C' D'
    constructor
    · rintro ⟨f, hf, rfl, rfl, rfl, rfl⟩
      exact map_fourth hf A B C
    · rintro rfl
      obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, -⟩ := three_images hV h A' B' C'
      exact ⟨f, hf, rfl, rfl, rfl, map_fourth hf A B C⟩

end Arche.Developments.ThreePoints.Claim5
