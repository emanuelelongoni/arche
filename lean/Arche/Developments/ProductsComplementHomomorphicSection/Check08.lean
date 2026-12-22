import Mathlib.Data.Fintype.Basic

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check08

set_option maxHeartbeats 2000000

abbrev Complement (H : Fin 4 → Prop) :=
  H 0 ∧ (∀ x y, H x → H y → H (x+y)) ∧ ¬ H 2 ∧ (H 1 ∨ H 3)

theorem certificate :
    (¬ ∃ s : Fin 2 → Fin 4, (s 1 = 1 ∨ s 1 = 3) ∧ ∀ x y, s (x+y) = s x + s y) ∧
    (∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 1+1 ∨ x = 1+1+1) ∧
    (¬ Complement (fun _ => True)) ∧
    (∀ H, Complement H → False) := by
  refine ⟨?_, by decide, fun h => h.2.2.1 trivial, ?_⟩
  · rintro ⟨s,hs,h⟩
    have a : s 0 = s 1 + s 1 := h 1 1
    have b : s 0 = s 0 + s 0 := h 0 0
    rw [a] at b
    exact (by decide : ∀ t : Fin 4, t = 1 ∨ t = 3 → t+t ≠ (t+t)+(t+t)) _ hs b
  · rintro H ⟨_,add,no,h | h⟩
    · exact no (add 1 1 h h)
    · exact no (add 3 3 h h)

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check08
