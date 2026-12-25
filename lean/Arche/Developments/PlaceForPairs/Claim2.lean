import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.PlaceForPairs.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.tensors.universal.place-for-pairs`, stated in the section "Build it".

The tensor product is Mathlib's `U ⊗[K] V`.
-/

open scoped TensorProduct

/-- The four products `(x₁y₁, x₁y₂, x₂y₁, x₂y₂)` of the pair `(u, v)`. -/
def s (u v : Fin 2 → ℝ) : Fin 4 → ℝ := ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]

/-- The claim `m2`. -/
theorem certificate :
    -- every point `(p, q, r, t) = s u v` satisfies `p t = q r`
    (∀ u v, s u v 0 * s u v 3 = s u v 1 * s u v 2) ∧
    -- the point `(1, 0, 0, 1)` does not, so it is not of the form `s u v`
    ((![1, 0, 0, 1] : Fin 4 → ℝ) 0 * (![1, 0, 0, 1] : Fin 4 → ℝ) 3 ≠
      (![1, 0, 0, 1] : Fin 4 → ℝ) 1 * (![1, 0, 0, 1] : Fin 4 → ℝ) 2) ∧
    (¬ ∃ u v, s u v = ![1, 0, 0, 1]) ∧
    -- it is a sum of two such points
    (![1, 0, 0, 1] : Fin 4 → ℝ) = s ![1, 0] ![1, 0] + s ![0, 1] ![0, 1] ∧
    -- the two calculations with tensors, over every field
    (∀ (K U V : Type*) [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V],
      (∀ v : V, (0 : U) ⊗ₜ[K] v = 0) ∧
      ∀ (u u' : U) (v v' : V), (u + u') ⊗ₜ[K] (v + v') =
        u ⊗ₜ[K] v + u ⊗ₜ[K] v' + u' ⊗ₜ[K] v + u' ⊗ₜ[K] v') := by
  have h1 : ∀ u v, s u v 0 * s u v 3 = s u v 1 * s u v 2 := by
    intro u v
    change u 0 * v 0 * (u 1 * v 1) = u 0 * v 1 * (u 1 * v 0)
    ring
  have h2 : (![1, 0, 0, 1] : Fin 4 → ℝ) 0 * (![1, 0, 0, 1] : Fin 4 → ℝ) 3 ≠
      (![1, 0, 0, 1] : Fin 4 → ℝ) 1 * (![1, 0, 0, 1] : Fin 4 → ℝ) 2 := by simp
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rintro ⟨u, v, h⟩
    have h3 := h1 u v
    rw [h] at h3
    exact h2 h3
  · ext i
    fin_cases i <;> simp [s]
  · intro K U V _ _ _ _ _
    refine ⟨fun v => TensorProduct.zero_tmul U v, fun u u' v v' => ?_⟩
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, ← add_assoc]

end Arche.Developments.PlaceForPairs.Claim2
