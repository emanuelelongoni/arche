import Mathlib.Data.ZMod.Basic

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check02
set_option maxHeartbeats 4000000
-- Bool under xor is C₂. Use additive coordinates in the cyclic target.
def counts (m : ℕ) [NeZero m] (inv : Bool) :=
  let φ := fun (x : Bool) (a : ZMod m) => if inv && x then -a else a
  let d := fun (a : ZMod m) (x : Bool) => if x then a else 0
  let Z := Finset.univ.filter fun a : ZMod m =>
    ∀ x y : Bool, d a (xor x y) = d a x + φ x (d a y)
  let B := Finset.univ.image fun a : ZMod m => (a - φ false a, a - φ true a)
  (Z.card, B.card)
theorem certificate :
    counts 6 true = (6,3) ∧ counts 6 false = (2,1) ∧
    counts 5 true = (5,5) ∧ counts 5 false = (1,1) := by decide
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check02
