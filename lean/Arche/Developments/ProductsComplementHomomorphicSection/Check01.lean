import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check01

set_option maxHeartbeats 2000000

def choices {A : Type} [Fintype A] [DecidableEq A] (p : A → ℕ) (j : ℕ) :=
  Finset.univ.filter (fun x => p x = j)

abbrev S := Equiv.Perm (Fin 3)
def parity (x : S) : ℕ := if Equiv.Perm.sign x = 1 then 0 else 1

-- The first coordinate chooses from the identity fibre.
def two {A : Type} [Fintype A] [DecidableEq A] (p : A → ℕ) (e : A) :=
  let t := (choices p 0) ×ˢ (choices p 1)
  (t.card, (t.filter fun x => x.1 = e).card)

def three :=
  let p := fun x : Fin 6 => x.val % 3
  let t := (choices p 0) ×ˢ ((choices p 1) ×ˢ (choices p 2))
  (t.card, (t.filter fun x => x.1 = 0).card)

theorem certificate :
    two (fun x : Fin 4 => x.val % 2) 0 = (4,2) ∧
    two parity 1 = (9,3) ∧ three = (8,4) ∧
    (∃! s : S → S, ∀ x, s x = x) ∧
    (∃! s : S → S, (∀ x, s x = x) ∧ s 1 = 1) := by
  refine ⟨by decide, by decide, by decide, ⟨id, fun _ => rfl, fun _ h => funext h⟩,
    ⟨id, ⟨fun _ => rfl, rfl⟩, fun _ h => funext h.1⟩⟩

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check01
