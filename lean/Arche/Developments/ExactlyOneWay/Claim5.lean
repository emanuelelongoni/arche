import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim5

/-!
Certificate for the claim `m5` of `dev.mod.free.basis.exactly-one-way`, stated in the section "When there are too many names".
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule

/-- The claim `m5`. -/
theorem certificate :
    -- `(a, b) ↦ 2a + 3b` is linear and onto, and its kernel is the set of multiples of `(3, -2)`
    (∃ f : ℤ × ℤ →ₗ[ℤ] ℤ, (∀ a b : ℤ, f (a, b) = 2 * a + 3 * b) ∧ Function.Surjective f ∧
      ∀ w : ℤ × ℤ, w ∈ LinearMap.ker f ↔ ∃ k : ℤ, w = k • (3, -2)) ∧
    -- additive maps out of `ℤ` with given values at `2` and `3`
    ∀ (N : Type*) [AddCommGroup N] (u v : N),
      (∃ f : ℤ →+ N, f 2 = u ∧ f 3 = v) ↔ (3 : ℤ) • u = (2 : ℤ) • v := by
  refine ⟨⟨(2 : ℤ) • LinearMap.fst ℤ ℤ ℤ + (3 : ℤ) • LinearMap.snd ℤ ℤ ℤ, fun a b => rfl,
    fun n => ⟨(-n, n), ?_⟩, fun ⟨a, b⟩ => ?_⟩, fun N _ u v => ⟨?_, fun h => ?_⟩⟩
  · change 2 * -n + 3 * n = n
    ring
  · rw [LinearMap.mem_ker]
    change 2 * a + 3 * b = 0 ↔ ∃ k : ℤ, (a, b) = (k * 3, k * -2)
    simp only [Prod.mk.injEq]
    exact ⟨fun h => ⟨a + b, by omega, by omega⟩, fun ⟨k, h₁, h₂⟩ => by omega⟩
  · rintro ⟨f, rfl, rfl⟩
    rw [← map_zsmul, ← map_zsmul]
    rfl
  · refine ⟨(zmultiplesHom N) (v - u), ?_, ?_⟩
    · change (2 : ℤ) • (v - u) = u
      rw [smul_sub, ← h, ← sub_smul]
      exact one_smul ℤ u
    · change (3 : ℤ) • (v - u) = v
      rw [smul_sub, h, ← sub_smul]
      exact one_smul ℤ v

end Arche.Developments.ExactlyOneWay.Claim5
