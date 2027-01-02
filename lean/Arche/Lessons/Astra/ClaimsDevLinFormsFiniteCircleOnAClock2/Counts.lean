import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Counts
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem values :
    (Finset.univ.image (fun x : ZMod 13 => 5*x^2)).card = 7 ∧
    (Finset.univ.image (fun p : ZMod 13 × ZMod 13 => 5*p.1^2 + 2*p.2^2)).card = 13 := by
  decide +kernel

theorem points :
    (Finset.univ.filter (fun p : ZMod 7 × ZMod 7 => 2*p.1^2 + 3*p.2^2 = 1)).card = 6 ∧
    (Finset.univ.filter (fun p : ZMod 11 × ZMod 11 => 2*p.1^2 + 3*p.2^2 = 1)).card = 10 := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Counts
