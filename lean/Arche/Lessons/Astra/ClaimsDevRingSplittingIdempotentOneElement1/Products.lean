import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSplittingIdempotentOneElement1.Products

open scoped Classical

theorem strict {n : ℕ} [NeZero n] (e : ZMod n) (h : e^2 ≠ e) :
    n < Fintype.card (Set.range (fun r : ZMod n => r * e)) *
        Fintype.card (Set.range (fun r : ZMod n => r * (1-e))) := by
  let f : ZMod n → Set.range (fun r : ZMod n => r * e) ×
      Set.range (fun r : ZMod n => r * (1-e)) := fun r =>
        (⟨_, r, rfl⟩, ⟨_, r, rfl⟩)
  have sum (r : ZMod n) : (f r).1.val + (f r).2.val = r := by
    change r * e + r * (1-e) = r
    ring
  have inj : Function.Injective f := by
    intro r s eq
    exact (sum r).symm.trans (by rw [eq, sum])
  have miss : ¬ Function.Surjective f := by
    intro onto
    obtain ⟨r, hr⟩ := onto (⟨e, 1, one_mul e⟩, ⟨0, 0, zero_mul _⟩)
    have re : r = e := (sum r).symm.trans (by rw [hr]; exact add_zero e)
    subst r
    apply h
    rw [sq]
    exact congrArg (fun z => z.1.val) hr
  simpa only [ZMod.card, Fintype.card_prod] using
    Fintype.card_lt_of_injective_not_surjective f inj miss

end Arche.Lessons.Astra.ClaimsDevRingSplittingIdempotentOneElement1.Products
