import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.factors.associates.forgetting-units`, stated in
"To divide is to contain" and "Proper divisors".
The ideal `(a)` is Mathlib's `Ideal.span {a}`. The first part says that it is the set of all
multiples of `a`.
-/

/-- In every commutative ring `(a)` is the set of the multiples of `a`; `a` divides `b` exactly if
`(b)` lies in `(a)`; `a` and `b` divide each other exactly if `(a) = (b)`; and `(a)` is the whole
ring exactly if `a` is a unit. In every integral domain, if `a` divides `b`, then no unit `u` gives
`b = u a` exactly if `(b)` lies in `(a)` and is not equal to it. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (a b : R),
      ((Ideal.span {a} : Ideal R) : Set R) = {x | ∃ r, x = r * a} ∧
      (a ∣ b ↔ Ideal.span {b} ≤ Ideal.span {a}) ∧
      ((a ∣ b ∧ b ∣ a) ↔ Ideal.span {a} = Ideal.span {b}) ∧
      (((Ideal.span {a} : Ideal R) : Set R) = Set.univ ↔ IsUnit a)) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (a b : R), a ∣ b →
      ((¬ ∃ u : R, IsUnit u ∧ b = u * a) ↔
        (Ideal.span {b} ≤ Ideal.span {a} ∧ Ideal.span {b} ≠ Ideal.span {a}))) := by
  refine ⟨fun R _ a b => ⟨?_, Ideal.span_singleton_le_span_singleton.symm, ?_, ?_⟩,
    fun R _ _ a b hab => ?_⟩
  · ext x
    simp only [SetLike.mem_coe, Ideal.mem_span_singleton', Set.mem_ofPred_eq, eq_comm]
  · rw [le_antisymm_iff, Ideal.span_singleton_le_span_singleton,
      Ideal.span_singleton_le_span_singleton, and_comm]
  · rw [← Ideal.span_singleton_eq_top, ← Submodule.top_coe (R := R), SetLike.coe_set_eq]
  · have hle := Ideal.span_singleton_le_span_singleton.2 hab
    rw [and_iff_right hle, not_iff_not, Ideal.span_singleton_eq_span_singleton]
    constructor
    · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
      exact (associated_unit_mul_right a _ v.isUnit).symm
    · intro h
      obtain ⟨v, hv⟩ := h.symm
      exact ⟨v, v.isUnit, by rw [← hv, mul_comm]⟩

end Arche.Developments.ForgettingUnits.Claim5
