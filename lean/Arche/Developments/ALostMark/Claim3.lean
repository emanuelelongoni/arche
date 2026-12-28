import Arche.Lessons.Next.N1Cancel.WrongFormula

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.power-additive.a-lost-mark`, stated under
"The numbers in the middle".
-/

open Arche.Lessons.Next.N1Cancel.WrongFormula

universe w

/-- The claim `m3`, for the rings of any universe. -/
theorem certificate (m n : ℕ) (_hm : 2 ≤ m) (hn : 2 ≤ n) :
    (∀ (R : Type w) [CommRing R] [CharP R m] (a b : R), (a + b) ^ n = a ^ n + b ^ n) ↔
      ∀ i, 0 < i → i < n → m ∣ n.choose i :=
  ⟨fun h i h0 hi => step2.{w} m n h i h0 hi,
    fun h R _ _ a b => expand m n hn (CharP.cast_eq_zero R m) h a b⟩

end Arche.Developments.ALostMark.Claim3
