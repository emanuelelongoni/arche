import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check08

abbrev D7 := DihedralGroup 7

def r : D7 := DihedralGroup.r 1
def s : D7 := DihedralGroup.sr 0

/-- The element `r^a s^b`. -/
def form (a : Fin 7) (b : Fin 2) : D7 := r ^ a.val * s ^ b.val

set_option maxRecDepth 8000 in
/-- The rule for products, on all exponents. -/
theorem rule : ∀ (i k : Fin 7) (j l : Fin 2),
    form i j * form k l = form (i + if j = 0 then k else -k) (j + l) := by decide

set_option maxRecDepth 8000 in
/-- The given relations hold, and each product has the keyed exponents and no others. -/
theorem certificate :
    r ^ 7 = 1 ∧ s ^ 2 = 1 ∧ s * r * s⁻¹ = r⁻¹ ∧ (∀ x : D7, ∃ a b, form a b = x) ∧
    (∀ a b, (r ^ 3 * s) * r ^ 5 = form a b ↔ a = 5 ∧ b = 1) ∧
    (∀ a b, (r ^ 2 * s) * (r ^ 6 * s) = form a b ↔ a = 3 ∧ b = 0) ∧
    (∀ a b, r ^ 6 * (r ^ 4 * s) = form a b ↔ a = 3 ∧ b = 1) ∧
    (∀ a b, s * r = form a b ↔ a = 6 ∧ b = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms rule
#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check08
