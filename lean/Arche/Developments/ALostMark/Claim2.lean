import Arche.Lessons.Next.N1Cancel.WrongFormula
import Mathlib.Data.Nat.Choose.Dvd

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.power-additive.a-lost-mark`, stated under
"The numbers in the middle".
-/

open Arche.Lessons.Next.N1Cancel.WrongFormula

/-- The claim `m2`. The first law of the page is the case `k = 1` of the last part. -/
theorem certificate (p : ℕ) (hp : p.Prime) :
    (∀ k, 0 < k → k < p → p ∣ p.choose k) ∧
    (∀ (R : Type*) [CommRing R] [CharP R p] (a b : R), (a + b) ^ p = a ^ p + b ^ p) ∧
    (∀ (R : Type*) [CommRing R] [CharP R p] (a b : R) (k : ℕ),
      (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k) := by
  refine ⟨fun k h0 hk => hp.dvd_choose_self h0.ne' hk, fun R _ _ a b => ?_,
    fun R _ _ a b k => step1 p k hp R a b⟩
  simpa using step1 p 1 hp R a b

end Arche.Developments.ALostMark.Claim2
