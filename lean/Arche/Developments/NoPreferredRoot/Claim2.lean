import Arche.Lessons.First.W7Embeddings.OneRoot
import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the section "Where can a root go?". `aeval x f` is the value `f(x)`. As in the reading, the
automorphism is obtained from `fld.embeddings.one-root`: `-x` is a root of the minimal polynomial
of `x`.
-/

open Polynomial IntermediateField ComplexConjugate
open Arche.Lessons.First.W7Embeddings

/-- The claim `m2`. -/
theorem certificate :
    -- a field `A` that consists of the numbers `p + qx` with `x² = -1`
    (∀ (A : Type*) [Field A] [Algebra ℝ A] (x : A), x ^ 2 = -1 →
      (∀ z : A, ∃ p q : ℝ, z = algebraMap ℝ A p + algebraMap ℝ A q * x) →
      -- `p + qx ↦ p - qx` is an automorphism over `ℝ`
      (∃ σ : A ≃ₐ[ℝ] A, ∀ p q : ℝ,
        σ (algebraMap ℝ A p + algebraMap ℝ A q * x) = algebraMap ℝ A p - algebraMap ℝ A q * x) ∧
      -- and a real equation holds for `x` exactly if it holds for `-x`
      ∀ f : ℝ[X], aeval x f = 0 ↔ aeval (-x) f = 0) ∧
    -- the non-real roots of a real polynomial come in conjugate pairs
    ∀ (f : ℝ[X]) (z : ℂ), aeval z f = 0 → aeval (conj z) f = 0 := by
  constructor
  · intro A _ _ x hx all
    obtain ⟨alg, minimal, -⟩ := OneRoot.square (K := ℝ) (d := -1) (s := x)
      (by rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]) (by rw [hx]; simp)
    have top : ℝ⟮x⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨p, q, rfl⟩ := all z
      exact add_mem (ℝ⟮x⟯.algebraMap_mem p)
        (mul_mem (ℝ⟮x⟯.algebraMap_mem q) (mem_adjoin_simple_self ℝ x))
    -- the embedding that sends `x` to the root `-x`
    obtain ⟨τ, ⟨fix, image⟩, -⟩ := OneRoot.generated (algebraMap ℝ A) alg top (b := -x)
      (by simp [minimal, hx])
    have value (p q : ℝ) : τ (algebraMap ℝ A p + algebraMap ℝ A q * x) =
        algebraMap ℝ A p - algebraMap ℝ A q * x := by
      rw [map_add, map_mul, fix, fix, image]
      ring
    -- applied twice it changes nothing, so it is bijective
    have twice : Function.Involutive τ := fun z => by
      obtain ⟨p, q, rfl⟩ := all z
      rw [value, map_sub, map_mul, fix, fix, image]
      ring
    let σ : A ≃ₐ[ℝ] A := AlgEquiv.ofCommutes (RingEquiv.ofBijective τ twice.bijective) fix
    have σx : σ x = -x := image
    refine ⟨⟨σ, value⟩, fun f => ?_⟩
    have carried : aeval (σ x) f = σ (aeval x f) := aeval_algHom_apply σ.toAlgHom x f
    rw [← σx, carried, map_eq_zero_iff σ σ.injective]
  · intro f z h
    have := aeval_algHom_apply Complex.conjAe.toAlgHom z f
    rw [h, map_zero] at this
    exact this

end Arche.Developments.NoPreferredRoot.Claim2
