import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Remainders

def fibreSize (n m : ℕ) (p : Fin 2 × Fin m) : ℕ :=
  ((Finset.range n).filter fun x => x % 2 = p.1.val ∧ x % m = p.2.val).card

theorem certificate :
    (∀ p : Fin 2 × Fin 3, fibreSize 6 3 p = 1) ∧
    (Finset.univ.filter fun p : Fin 2 × Fin 6 => fibreSize 12 6 p = 0).card = 6 ∧
    (Finset.univ.filter fun p : Fin 2 × Fin 6 => fibreSize 12 6 p = 2).card = 6 := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevCatProductsComparisonKnownByArrows1.Remainders
