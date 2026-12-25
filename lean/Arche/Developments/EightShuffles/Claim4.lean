import Mathlib.GroupTheory.Perm.Cycle.Concrete

set_option autoImplicit false

namespace Arche.Developments.EightShuffles.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.permutations.cycle-decomposition.eight-shuffles`, stated
in the problem "Half a step". The four points `1, 2, 3, 4` of the text are `0, 1, 2, 3` here.
-/

/-- The claim `m4`: `(1 3 2 4)` done twice is `(1 2)(3 4)`, and no permutation of four points done
twice is `(1 2)`. -/
theorem certificate :
    (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) ^ 2 = c[0, 1] * c[2, 3] ∧
    ¬ ∃ s : Equiv.Perm (Fin 4), s ^ 2 = c[0, 1] := by
  decide

end Arche.Developments.EightShuffles.Claim4
