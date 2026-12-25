import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated at "In M two
different numbers are never isomorphic". `Matrix (Fin m) (Fin n) ℝ` is the set of the real tables with `m` rows
and `n` columns; `m` and `n` may be `0`.
-/

/-- Claim `m1`. If an `m × n` and an `n × m` table undo each other, then `m = n`. Two real vector spaces of the
same finite dimension are isomorphic. -/
theorem certificate :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      A * B = 1 → B * A = 1 → m = n) ∧
    ∀ (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
      Module.finrank ℝ V = Module.finrank ℝ W → Nonempty (V ≃ₗ[ℝ] W) := by
  refine ⟨fun m n A B hAB hBA => ?_, fun V W _ _ _ _ _ _ h => ⟨LinearEquiv.ofFinrankEq V W h⟩⟩
  have e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin'OfInv hBA hAB
  simpa using e.finrank_eq.symm

end Arche.Developments.ComputerMisses.Claim1
