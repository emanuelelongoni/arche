import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Profiles

variable {α : Type*} [Fintype α] [DecidableEq α]

def two (p : Finset α × Finset α) := ((p.1 \ p.2).card, (p.1 ∩ p.2).card)
def three (p : Finset α × Finset α) := (two p, (p.2 \ p.1).card)

end Arche.Lessons.Astra.ClaimsDevLingQuantityCountedSixtyFiveThousand1.Profiles
