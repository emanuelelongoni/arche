import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Module.Basic

set_option autoImplicit false

namespace Arche.Developments.ChangingPlaces.Claim5

open Polynomial Module Submodule

/-!
Certificate for the claim `m5` of `dev.lin.dimension.size.changing-places`, stated in the pause of
the section "Checking one half".
-/

/-- The claim `m5`, for every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- `1, x, x^2, ...` is a basis of the space of all polynomials
    (∃ b : Basis ℕ K K[X], ∀ n, b n = X ^ n) ∧
    -- `x, x^2, x^3, ...` is independent
    LinearIndependent K (fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) ∧
    -- it does not span: it does not reach 1
    (1 : K[X]) ∉ span K (Set.range fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) ∧
    span K (Set.range fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) ≠ ⊤ ∧
    -- `n ↦ n + 1` matches the places of the two families one to one, and with them the vectors
    Function.Bijective (fun n : ℕ => (⟨n + 1, Nat.le_add_left 1 n⟩ : {k : ℕ // 1 ≤ k})) ∧
    ∃ f : K[X] → K[X], (∀ n : ℕ, f (X ^ n) = X ^ (n + 1)) ∧
      Set.BijOn f (Set.range fun n : ℕ => (X ^ n : K[X]))
        (Set.range fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) := by
  have hb : ∀ n, basisMonomials K n = X ^ n := fun n => by
    rw [coe_basisMonomials]
    exact monomial_one_right_eq_X_pow n
  have hli : LinearIndependent K (fun n : ℕ => (X ^ n : K[X])) := by
    have h := (basisMonomials K).linearIndependent
    rwa [show ⇑(basisMonomials K) = fun n : ℕ => (X ^ n : K[X]) from funext hb] at h
  have h1 : (1 : K[X]) ∉
      span K (Set.range fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) := by
    intro h
    have hle : span K (Set.range fun k : {k : ℕ // 1 ≤ k} => (X ^ (k : ℕ) : K[X])) ≤
        LinearMap.ker (Polynomial.lcoeff K 0) := by
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      have : (0 : ℕ) ≠ k := by have := k.2; omega
      simp [coeff_X_pow, this]
    have := hle h
    simp at this
  refine ⟨⟨basisMonomials K, hb⟩, hli.comp _ Subtype.val_injective, h1, fun h => ?_, ⟨?_, ?_⟩,
    fun p => p * X, fun n => (pow_succ X n).symm, ?_, ?_, ?_⟩
  · exact h1 (h ▸ mem_top)
  · intro a b h
    simpa using h
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, Subtype.ext (Nat.sub_add_cancel hk)⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨⟨n + 1, Nat.le_add_left 1 n⟩, pow_succ X n⟩
  · intro p _ q _ h
    exact mul_right_cancel₀ X_ne_zero h
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    refine ⟨X ^ (k - 1), ⟨k - 1, rfl⟩, ?_⟩
    change X ^ (k - 1) * X = X ^ k
    rw [← pow_succ, Nat.sub_add_cancel hk]

end Arche.Developments.ChangingPlaces.Claim5
