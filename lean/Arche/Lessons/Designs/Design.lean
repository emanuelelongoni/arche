import Mathlib

namespace Arche.Lessons.Designs.Design
open Finset
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq X]

/-- Indexed blocks. Distinct indices may have the same underlying set. -/
structure Family (X J : Type) [Fintype X] [Fintype J] [DecidableEq X]
    (t k l : ℕ) where
  block : J → Finset X
  lower : 1 ≤ t
  middle : t ≤ k
  upper : k < Fintype.card X
  positive : 1 ≤ l
  size : ∀ j, (block j).card = k
  cover : ∀ T : Finset X, T.card = t → #{j | T ⊆ block j} = l

def through (B : J → Finset X) (I : Finset X) := #{j | I ⊆ B j}

end Arche.Lessons.Designs.Design
