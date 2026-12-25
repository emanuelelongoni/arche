import Arche.Developments.OneEquationOrNone.Claim3

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the section "What does it generate?". `(aeval a).range` is the ring `K[a]` of all values `f(a)`,
and `Ideal.span {m}` is the ideal `(m)` of the multiples of `m`.
-/

open Polynomial
open Arche.Lessons.First.W7Extensions
open Claim3 (IsMinimal)

/-- The claim `m4`. -/
theorem certificate (K L : Type*) [Field K] [Field L] [Algebra K L] (a : L)
    (ha : IsAlgebraic K a) :
    -- `a` has exactly one minimal polynomial `m`
    (∃! m : K[X], IsMinimal a m) ∧
    ∀ m : K[X], IsMinimal a m →
      -- two polynomials have the same value at `a` exactly when they differ by a multiple of `m`
      (∀ f g : K[X], aeval a f = aeval a g ↔ m ∣ f - g) ∧
      -- and the class of `f` in `K[X]/(m)` goes to `f(a)` under an isomorphism onto `K[a]`
      ∃ e : (K[X] ⧸ Ideal.span {m}) ≃ₐ[K] (aeval a : K[X] →ₐ[K] L).range,
        ∀ f : K[X], (e (Ideal.Quotient.mk _ f) : L) = aeval a f := by
  have generates (m : K[X]) (hm : IsMinimal a m) : OneElement.Generates a m := by
    rw [(MinimalPolynomial.minimal_polynomial a m hm.monic hm.root).2.mpr hm.least]
    exact MinimalPolynomial.generates_minpoly ha
  obtain ⟨m₀, h₀, unique⟩ := OneElement.exists_unique_generator ha
  refine ⟨⟨m₀, ⟨h₀.1, OneElement.root h₀, fun _ => OneElement.smallest h₀⟩,
    fun m hm => unique m (generates m hm)⟩, fun m hm => ⟨fun f g => ?_, ?_⟩⟩
  · rw [← (generates m hm).2, map_sub, sub_eq_zero]
  · exact ⟨OneElement.quotientEquiv (generates m hm), OneElement.quotientEquiv_mk (generates m hm)⟩

end Arche.Developments.OneEquationOrNone.Claim4
