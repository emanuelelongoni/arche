import Arche.Lessons.Astra.NtPlacesNumbers2.Seven
import Arche.Lessons.Astra.NtPlacesNumbers2.Global

/-! All three answers and both local statements in the remarks. -/

noncomputable section
namespace Arche.Lessons.Astra.NtPlacesNumbers2.Three

open Function Module NumberField
open scoped Classical NumberField
open Arche.Lessons.Astra.NtPlacesNumbers2 Arche.Lessons.Astra.NtPlacesNumbers2.Shared


open Arche.Lessons.QuadraticForms.Shared
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- x.nt.places.three-cubics.solution. Only the second equation has the requested solution. -/
theorem certificate :
    (¬ ∃ x y z : ℤ, (x,y,z) ≠ (0,0,0) ∧ x^3+2*y^3+7*z^3 = 0) ∧
    (∃ x y z : ℤ, (x,y,z) = (1,1,1) ∧ (x,y,z) ≠ (0,0,0) ∧ x^3+2*y^3 = 3*z^3) ∧
    (¬ ∃ x y : ℚ, 3*x^3+4*y^3 = 5) ∧
    (¬ ∃ x y z : ℚ_[7], (x,y,z) ≠ (0,0,0) ∧ x^3+2*y^3+7*z^3 = 0) ∧
    (∀ v : Place, ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ 3*x^3+4*y^3+5*z^3 = 0) := by
  refine ⟨?_,⟨1,1,1,rfl,by decide,by decide⟩,?_,?_,Arche.Lessons.Places.Selmer.selmer⟩
  · rintro ⟨x,y,z,ne,h⟩; exact ne (Seven.integers x y z h)
  · rintro ⟨x,y,h⟩; exact Global.affine x y h
  · rintro ⟨x,y,z,ne,h⟩; exact ne (Seven.local_seven x y z h)

end Arche.Lessons.Astra.NtPlacesNumbers2.Three
