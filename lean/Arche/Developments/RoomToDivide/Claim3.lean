import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Polynomial.Basic

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
pause after the theorem "Room to divide". `K × K` carries the addition and multiplication entry by
entry.
-/

open Polynomial Module

/-- The claim `m3`. -/
theorem certificate (K : Type*) [Field K] :
    -- multiplication by `X` on `K[X]` is linear and injective and does not reach 1
    (∃ T : K[X] →ₗ[K] K[X], (∀ f, T f = X * f) ∧ Function.Injective T ∧ ¬ ∃ f, T f = 1) ∧
    -- `K[X]` has no finite basis
    (∀ ι : Type*, Finite ι → IsEmpty (Basis ι K K[X])) ∧
    -- multiplication by `(1, 0)` on `K × K` sends `(v, w)` to `(v, 0)`
    (∀ v w : K, ((1, 0) : K × K) * (v, w) = (v, 0)) ∧
    -- it is not injective and does not reach `(1, 1)`, the 1 of `K × K`
    ¬ Function.Injective (fun p : K × K => (1, 0) * p) ∧
    (¬ ∃ p : K × K, (1, 0) * p = (1, 1)) ∧ (1 : K × K) = (1, 1) ∧
    -- `c ↦ (c, c)` embeds `K` as a ring; multiples by `c` are products with `(c, c)`, and with
    -- them `K × K` has dimension 2
    (∃ i : K →+* K × K, (∀ c, i c = (c, c)) ∧ Function.Injective i ∧
      ∀ (c : K) (p : K × K), c • p = i c * p) ∧
    finrank K (K × K) = 2 ∧
    -- two factors other than 0 with the product 0
    ((1, 0) : K × K) ≠ 0 ∧ ((0, 1) : K × K) ≠ 0 ∧ ((1, 0) : K × K) * (0, 1) = 0 := by
  refine ⟨⟨LinearMap.mulLeft K X, fun _ => rfl, fun f g h => ?_, ?_⟩, fun ι _ => ⟨fun b => ?_⟩,
    by simp, fun h => ?_, ?_, rfl,
    ⟨algebraMap K (K × K), fun _ => rfl, fun _ _ h => congrArg Prod.fst h, fun _ _ => rfl⟩,
    ?_, by simp, by simp, by simp⟩
  · exact mul_left_cancel₀ X_ne_zero h
  · rintro ⟨f, hf⟩
    have := congrArg (fun p : K[X] => p.coeff 0) hf
    simp at this
  · have : Module.Finite K K[X] := .of_basis b
    exact Polynomial.not_finite this
  · have := h (show ((1, 0) : K × K) * (0, 0) = (1, 0) * (0, 1) by simp)
    simp at this
  · rintro ⟨p, hp⟩
    simpa using congrArg Prod.snd hp
  · rw [finrank_prod, finrank_self]

end Arche.Developments.RoomToDivide.Claim3
