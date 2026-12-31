import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Net

/- We use the incidence description in geo.quotient-surfaces.three-chains (a).
For the three pole orders p, none represents the middle line and some ⟨i,k⟩
represents E_{i,k+1}. The last index of each chain touches the middle. -/
abbrev Arm (p : Fin 3 → ℕ) (i : Fin 3) := Fin (p i - 1)
abbrev Line (p : Fin 3 → ℕ) := Option (Σ i, Arm p i)

def Cross {p : Fin 3 → ℕ} : Line p → Line p → Prop
  | none, none => False
  | none, some a => a.2.val + 1 = p a.1 - 1
  | some a, none => a.2.val + 1 = p a.1 - 1
  | some a, some b => a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

def tetrahedron (i : Fin 3) : ℕ := if i = 0 then 2 else 3
def pentagon (i : Fin 3) : ℕ := if i = 2 then 5 else 2

theorem tetrahedron_lines :
    Fintype.card (Arm tetrahedron 0) = 1 ∧
    Fintype.card (Arm tetrahedron 1) = 2 ∧
    Fintype.card (Arm tetrahedron 2) = 2 ∧
    Fintype.card (Line tetrahedron) = 6 := by
  simp only [Line, Arm, Fintype.card_option, Fintype.card_sigma,
    Fin.sum_univ_three, Fintype.card_fin]
  decide

theorem pentagon_fork :
    Fintype.card (Arm pentagon 0) = 1 ∧
    Fintype.card (Arm pentagon 1) = 1 ∧
    Fintype.card (Arm pentagon 2) = 4 ∧
    ∃ c a b d : Line pentagon, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      Cross c a ∧ Cross c b ∧ Cross c d := by
  refine ⟨Fintype.card_fin _, Fintype.card_fin _, Fintype.card_fin _,
    none, some ⟨0, ⟨0, by decide⟩⟩, some ⟨1, ⟨0, by decide⟩⟩,
    some ⟨2, ⟨3, by decide⟩⟩, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;> decide

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Net
