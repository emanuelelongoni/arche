import Arche.Lessons.Rings.Splitting
import Mathlib.Algebra.Ring.Prod

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim7
open Arche.RingSplitting

/-!
Certificate for the claim `m7` of `dev.ring.splitting.idempotent.one-element`, stated in the section
"An idempotent that does not commute".

The pair `(re, rf)` is taken in `R × R`, where products are formed one coordinate at a time. The proof
is the computation of the text: the map is applied to the products `e * r` and `f * r`.
`Arche.RingSplitting.separateIff` has the same conclusion by another argument, with the ideals `Re`
and `Rf`, and is not used.
-/

universe u

/-- The claim `m7`, with the equations of the computation. -/
theorem certificate (R : Type u) [Ring R] (e f : R) (ee : e * e = e) (hf : f = 1 - e)
    (h : ∀ r s : R, ((r * s) * e, (r * s) * f) = (r * e, r * f) * (s * e, s * f)) :
    (∀ r : R, e * r * f = 0 ∧ f * r * e = 0 ∧ e * r = e * r * e ∧ e * r * e = r * e) ∧
      Central e := by
  subst hf
  have p := complement ee
  have key (r : R) : e * r * (1 - e) = 0 ∧ (1 - e) * r * e = 0 ∧
      e * r = e * r * e ∧ e * r * e = r * e := by
    -- the second part of `er`, and the product `(ef)(rf)` of the second parts
    have h1 : e * r * (1 - e) = 0 := by
      have := congrArg Prod.snd (h e r)
      rwa [Prod.mk_mul_mk, p.ef, zero_mul] at this
    -- the first part of `fr`, and the product `(fe)(re)` of the first parts
    have h2 : (1 - e) * r * e = 0 := by
      have := congrArg Prod.fst (h (1 - e) r)
      rwa [Prod.mk_mul_mk, p.fe, zero_mul] at this
    refine ⟨h1, h2, ?_, ?_⟩
    · rwa [mul_sub, mul_one, sub_eq_zero] at h1
    · rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
      exact h2.symm
  exact ⟨key, fun r => (key r).2.2.1.trans (key r).2.2.2⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Claim7
