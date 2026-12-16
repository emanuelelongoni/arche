import Arche.Lessons.Homomorphisms.Homomorphisms

open Arche.Lessons.Homomorphisms MulOpposite
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G)

example : f a = f b ↔ a⁻¹ * b ∈ f.ker := homEqualValueByLeftCancellation f a b
example : f a = f b ↔ b * a⁻¹ ∈ f.ker := homEqualValueByRightCancellation f a b

example : {b | f b = f a} = a • (f.ker : Set G) ∧ {b | f b = f a} = op a • (f.ker : Set G) :=
  homFibreLeftAndRightCosets f a

#print axioms homEqualValueByLeftCancellation
#print axioms homEqualValueByRightCancellation
#print axioms homFibreLeftAndRightCosets
