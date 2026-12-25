import Arche.Lessons.First.W7Embeddings.FalseCount
import Arche.Developments.ConsistentChoices.Claim2

set_option autoImplicit false

namespace Arche.Developments.ConsistentChoices.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.embeddings.count.consistent-choices`, stated in the
section "When roots fall together".

`RatFunc (ZMod p)` is the field of fractions of polynomials over the field with `p` elements, and
`RatFunc.X` is the variable `t`.
-/

open Polynomial IntermediateField Module Arche.Lessons.First.W7Embeddings

/-- The claim `m3`, for every prime number `p` and `K = 𝔽_p(t)`. -/
theorem certificate (p : ℕ) [Fact p.Prime] :
    -- `t` has no `p`-th root in `K`
    (∀ x : RatFunc (ZMod p), x ^ p ≠ RatFunc.X) ∧
    -- some extension of `K` contains a `p`-th root of `t`
    (∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc (ZMod p)) E) (b : E),
      b ^ p = algebraMap (RatFunc (ZMod p)) E RatFunc.X) ∧
    -- let `b` be such an element, in any extension `E`
    ∀ (E : Type*) [Field E] [Algebra (RatFunc (ZMod p)) E] (b : E),
      b ^ p = algebraMap (RatFunc (ZMod p)) E RatFunc.X →
      -- the minimal polynomial is `X^p - t`, and this is `(X - b)^p`
      minpoly (RatFunc (ZMod p)) b = X ^ p - C RatFunc.X ∧
      (X ^ p - C RatFunc.X : (RatFunc (ZMod p))[X]).map (algebraMap (RatFunc (ZMod p)) E) =
        (X - C b) ^ p ∧
      -- the degree
      finrank (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮b⟯ = p ∧
      -- exactly one embedding over `K` into any field that contains `K(b)`
      ∀ (Ω : Type*) [Field Ω] [Algebra (RatFunc (ZMod p)) Ω] [Algebra (RatFunc (ZMod p))⟮b⟯ Ω]
        [IsScalarTower (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮b⟯ Ω],
        ∃! _τ : (RatFunc (ZMod p))⟮b⟯ →ₐ[RatFunc (ZMod p)] Ω, True := by
  have hp : p.Prime := Fact.out
  refine ⟨SharedCount.no_root p, FalseCount.exists_root p, fun E _ _ b hb =>
    ⟨?_, FalseCount.factor hb, FalseCount.degree hb, fun Ω _ _ _ _ => ?_⟩⟩
  · exact Polynomial.map_injective _ (algebraMap (RatFunc (ZMod p)) E).injective
      ((FalseCount.minpoly_eq hb).trans (FalseCount.factor hb).symm)
  · refine ⟨IsScalarTower.toAlgHom _ _ Ω, trivial, fun τ _ => ?_⟩
    -- the images of `b` under two embeddings are `p`-th roots of `t`, so they are equal
    have : CharP Ω p :=
      charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) Ω).injective p
    have hg : AdjoinSimple.gen (RatFunc (ZMod p)) b ^ p =
        algebraMap (RatFunc (ZMod p)) (RatFunc (ZMod p))⟮b⟯ RatFunc.X := Subtype.ext hb
    have root (ρ : (RatFunc (ZMod p))⟮b⟯ →ₐ[RatFunc (ZMod p)] Ω) :
        ρ (AdjoinSimple.gen (RatFunc (ZMod p)) b) ^ p =
          algebraMap (RatFunc (ZMod p)) Ω RatFunc.X := by
      rw [← map_pow, hg, ρ.commutes]
    refine algHom_ext_of_eq_adjoin (RatFunc (ZMod p)) (s := {b}) rfl fun x hx => ?_
    obtain rfl : x = b := hx
    exact Claim2.root_unique hp (root τ) (root _)

end Arche.Developments.ConsistentChoices.Claim3
