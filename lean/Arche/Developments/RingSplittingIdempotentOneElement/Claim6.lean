import Arche.Developments.RingSplittingIdempotentOneElement.Shared
import Arche.Lessons.Rings.SeveralRemaindersValues

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim6
open Arche.RingSplitting Shared Polynomial

/-!
Certificate for the claim `m6` of `dev.ring.splitting.idempotent.one-element`, stated in the section
"An idempotent that is missing".

That the only idempotents of `ℤ[x]/(x² - 1)` are `0` and `1` is part of
`ring.crt.values-at-one-and-minus-one`, which the text shows. It is proved in
`Arche.Rings.SeveralRemaindersValues.idempotents`, by the pairs of values `(g(1), g(-1))`.
-/

universe v w

/-- The ring `ℤ[x]/(x² - 1)`. -/
abbrev Q : Type := ℤ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℤ[X])

/-- The class of `x`. -/
noncomputable def x : Q := Ideal.Quotient.mk _ X

theorem x_sq : x ^ 2 = 1 := by
  rw [x, ← map_pow, ← map_one (Ideal.Quotient.mk _)]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)

open Arche.Rings.SeveralRemaindersValues (intIso eps) in
/-- The values at `1` and `-1`, as a map on the classes. -/
noncomputable def values : Q →+* ℤ × ℤ := (eps ℤ).range.subtype.comp intIso.toRingHom

theorem values_mk (g : ℤ[X]) : values (Ideal.Quotient.mk _ g) = (g.eval 1, g.eval (-1)) := rfl

theorem values_linear (a b : ℤ) : values (a + b * x) = (a + b, a - b) := by
  have hx : values x = (1, -1) := by rw [x, values_mk, eval_X, eval_X]
  rw [map_add, map_mul, map_intCast, map_intCast, hx]
  exact Prod.ext (by simp) (by simp [sub_eq_add_neg])

/-- Since `x² = 1`, every element is `a + bx`. The two values determine `a` and `b`. -/
theorem linear (z : Q) : ∃! p : ℤ × ℤ, z = p.1 + p.2 * x := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨q, h⟩ := Arche.Rings.SeveralRemaindersValues.reduce g
  refine ⟨(Arche.Rings.SeveralRemaindersValues.evenSum g,
    Arche.Rings.SeveralRemaindersValues.oddSum g), ?_, ?_⟩
  · have hq : Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set ℤ[X])) (q * (X ^ 2 - 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ q (Ideal.mem_span_singleton_self _))
    beta_reduce
    conv_lhs => rw [h, map_add, hq, add_zero, map_add, map_mul]
    simp [x]
  · intro p hp
    have e := Prod.mk.inj ((values_linear p.1 p.2).symm.trans
      ((congrArg values hp).symm.trans (Arche.Rings.SeveralRemaindersValues.values g)))
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- The claim `m6`. -/
theorem certificate :
    x = Ideal.Quotient.mk _ X ∧ x ^ 2 = 1 ∧ (1 + x) ^ 2 = 2 * (1 + x) ∧
    -- every element is `a + bx` with integers `a` and `b`, in only one way
    (∀ z : Q, ∃! p : ℤ × ℤ, z = p.1 + p.2 * x) ∧
    -- `values` sends the class of `g` to `(g(1), g(-1))`, and `a + bx` to `(a + b, a - b)`
    (∀ g : ℤ[X], values (Ideal.Quotient.mk _ g) = (g.eval 1, g.eval (-1))) ∧
    (∀ a b : ℤ, values (a + b * x) = (a + b, a - b)) ∧
    -- no product of two nonzero rings
    ∀ (A : Type v) (B : Type w) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (Q ≃+* A × B) := by
  refine ⟨rfl, x_sq, ?_, linear, values_mk, values_linear, no_product fun e ee _ => ?_⟩
  · calc (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
      _ = 2 * (1 + x) := by rw [x_sq]; ring
  · exact (Arche.Rings.SeveralRemaindersValues.idempotents e).mp ((pow_two e).trans ee)

end Arche.Developments.RingSplittingIdempotentOneElement.Claim6
