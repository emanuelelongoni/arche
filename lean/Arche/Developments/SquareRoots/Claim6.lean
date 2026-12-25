import Arche.Lessons.Repairs.FalseNear

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim6

open Arche.Lessons.Repairs

/-!
Certificate for the claim `m6` of `dev.grp.sections.cocycle.square-roots`, stated in the section
"Without a jump". `Circle` is the group of the complex numbers of absolute value 1, with the
topology of the plane.

The proof is the one of the page, in the lesson `FalseNear`: if `r 1 = 1`, the function
`r (e^{iθ})² / r (e^{2iθ})` has only the values 1 and -1 for `θ` from 0 to `π`, begins with 1 and
ends with -1, against the intermediate value theorem; otherwise one takes `-r`.
-/

/-- The claim `m6`. -/
theorem certificate : ¬∃ r : Circle → Circle, Continuous r ∧ ∀ x, r x ^ 2 = x :=
  fun ⟨r, hc, hr⟩ => FalseNear.no_continuous r hr hc

end Arche.Developments.SquareRoots.Claim6
