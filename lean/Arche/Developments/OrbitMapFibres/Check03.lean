import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check03

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-03`.

In S3 acting on {1, 2, 3} (the points are 0, 1, 2 of `Fin 3`), the fibre of the orbit map
of the point 1 over the point 2 is F = {σ | σ 0 = 1} = {(1 2), (1 2 3)}. With
G1 = {e, (2 3)} the stabiliser of 1 and G2 = {e, (1 3)} the stabiliser of 2, claimed:
G1, G2 and F are what they are named; the left cosets (1 2) G1 and (1 2 3) G1 equal F;
the right coset G1 (1 2) is not F (it is {(1 2), (1 3 2)}); the right coset G2 (1 2) equals F.
Products compose right to left, as `*` does on `Equiv.Perm`.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The stabiliser {e, (2 3)} of the point 1 (here 0). -/
def G₁ : Finset S3 := {1, Equiv.swap 1 2}

/-- The stabiliser {e, (1 3)} of the point 2 (here 1). -/
def G₂ : Finset S3 := {1, Equiv.swap 0 2}

/-- The fibre {(1 2), (1 2 3)}. -/
def F : Finset S3 := {Equiv.swap 0 1, finRotate 3}

/-- G₁ and G₂ are the stabilisers, and F is the set of elements sending 0 to 1. -/
theorem the_sets_are_what_they_are :
    (∀ σ : S3, σ ∈ G₁ ↔ σ 0 = 0) ∧ (∀ σ : S3, σ ∈ G₂ ↔ σ 1 = 1) ∧
      (∀ σ : S3, σ ∈ F ↔ σ 0 = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Option 0 is right: (1 2) G₁ = F. -/
theorem option0 : G₁.image (fun k => Equiv.swap 0 1 * k) = F := by
  decide

/-- Option 1 is right: (1 2 3) G₁ = F. -/
theorem option1 : G₁.image (fun k => finRotate 3 * k) = F := by
  decide

/-- Option 2 is wrong: G₁ (1 2) is not F; it is {(1 2), (1 3 2)}, and (1 3 2) sends 1 to 3. -/
theorem option2 :
    G₁.image (fun k => k * Equiv.swap 0 1) ≠ F ∧
    G₁.image (fun k => k * Equiv.swap 0 1) = {Equiv.swap 0 1, (finRotate 3)⁻¹} ∧
    (finRotate 3)⁻¹ 0 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Option 3 is right: G₂ (1 2) = F. -/
theorem option3 : G₂.image (fun k => k * Equiv.swap 0 1) = F := by
  decide

/-- The whole check. -/
theorem certificate :
    ((∀ σ : S3, σ ∈ G₁ ↔ σ 0 = 0) ∧ (∀ σ : S3, σ ∈ G₂ ↔ σ 1 = 1) ∧
      (∀ σ : S3, σ ∈ F ↔ σ 0 = 1)) ∧
    G₁.image (fun k => Equiv.swap 0 1 * k) = F ∧
    G₁.image (fun k => finRotate 3 * k) = F ∧
    (G₁.image (fun k => k * Equiv.swap 0 1) ≠ F ∧
      G₁.image (fun k => k * Equiv.swap 0 1) = {Equiv.swap 0 1, (finRotate 3)⁻¹} ∧
      (finRotate 3)⁻¹ 0 = 2) ∧
    G₂.image (fun k => k * Equiv.swap 0 1) = F :=
  ⟨the_sets_are_what_they_are, option0, option1, option2, option3⟩

end Arche.Developments.OrbitMapFibres.Check03
