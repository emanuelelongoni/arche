import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.dual.annihilator.equations-of-a-subspace`, the example
in the section "One measurement finds out a stranger".
-/

/-- The functional `x - y + z` on `ℝ³`. -/
def measure : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 - LinearMap.proj 1 + LinearMap.proj 2

/-- The claim `m3`. -/
theorem certificate :
    -- the functional is `x - y + z`
    (∀ x y z : ℝ, measure ![x, y, z] = x - y + z) ∧
    -- it is 0 at both vectors and 1 at the third
    measure ![1, 1, 0] = 0 ∧ measure ![0, 1, 1] = 0 ∧ measure ![1, 0, 0] = 1 ∧
    -- so the third is not in the span of the two
    (![1, 0, 0] : Fin 3 → ℝ) ∉ Submodule.span ℝ {![1, 1, 0], ![0, 1, 1]} := by
  have h : ∀ x y z : ℝ, measure ![x, y, z] = x - y + z := fun x y z => by simp [measure]
  have h1 : measure ![1, 1, 0] = 0 := by rw [h]; norm_num
  have h2 : measure ![0, 1, 1] = 0 := by rw [h]; norm_num
  have h3 : measure ![1, 0, 0] = 1 := by rw [h]; norm_num
  refine ⟨h, h1, h2, h3, fun hmem => ?_⟩
  have hle : Submodule.span ℝ {![1, 1, 0], ![0, 1, 1]} ≤ LinearMap.ker measure := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact h1
    · exact h2
  have h0 : measure ![1, 0, 0] = 0 := hle hmem
  rw [h3] at h0
  exact one_ne_zero h0

end Arche.Developments.EquationsOfASubspace.Claim3
