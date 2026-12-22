import Mathlib.Data.Fintype.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check02

set_option maxHeartbeats 2000000

def rule (a b c : ℤ) (x : Fin 3) := if x = 0 then a else if x = 1 then b else c
abbrev Sec (s : Fin 3 → ℤ) := ∀ x, s x % 3 = x.val
abbrev Hom (s : Fin 3 → ℤ) := ∀ x y, s (x + y) = s x + s y

theorem certificate :
    Sec (rule 0 1 2) ∧ ¬ Hom (rule 0 1 2) ∧
    Sec (rule 3 4 5) ∧ rule 3 4 5 0 ≠ 0 ∧
    Sec (rule 0 4 (-4)) ∧ rule 0 4 (-4) 0 = 0 ∧
    ¬ Sec (rule 0 2 1) ∧ ∀ s, Sec s → ¬ Hom s := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, by decide, ?_⟩
  intro s hs h
  have a : s 2 = s 1 + s 1 := h 1 1
  have b : s 0 = s 2 + s 1 := h 2 1
  have c : s 0 = s 0 + s 0 := h 0 0
  have d : s 1 % 3 = 1 := hs 1
  omega

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check02
