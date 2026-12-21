import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Check01

/-!
Certificate for the check `dev.grp.actions.burnside.counting-orbits.check-01`.

In `Equiv.Perm (Fin 5)` acting on `Fin 5`, the set `G4 = {e, (1 2), (3 4), (1 2)(3 4)}`
(one-based cycles; `(1 2)` is `Equiv.swap 0 1`, `(3 4)` is `Equiv.swap 2 3`) has 4 elements
and is a subgroup (it contains `1` and is closed under products and inverses). The orbit of a
point `x` is `G4.image (fun g => g x)`. The set of orbits has exactly 3 elements, and they are
`{0, 1}`, `{2, 3}` and `{4}`, that is the one-based `{1, 2}`, `{3, 4}` and `{5}`.
-/

/-- The group `{e, (1 2), (3 4), (1 2)(3 4)}` as a finset of permutations of `Fin 5`. -/
def G4 : Finset (Equiv.Perm (Fin 5)) :=
  {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3}

/-- The orbit of a point `x` under `G4`. -/
def orbit (x : Fin 5) : Finset (Fin 5) := G4.image (fun g => g x)

/-- `G4` has 4 elements and is a subgroup. -/
theorem G4_subgroup :
    G4.card = 4 ∧ (1 : Equiv.Perm (Fin 5)) ∈ G4 ∧
      ∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4 ∧ a⁻¹ ∈ G4 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · set_option maxRecDepth 100000 in decide

/-- There are exactly 3 orbits. -/
theorem three_orbits : (Finset.univ.image orbit).card = 3 := by
  decide

/-- The orbits are `{0, 1}`, `{2, 3}`, `{4}`. -/
theorem the_orbits :
    Finset.univ.image orbit = ({{0, 1}, {2, 3}, {4}} : Finset (Finset (Fin 5))) := by
  decide

/-- The whole check. -/
theorem certificate :
    (G4.card = 4 ∧ (1 : Equiv.Perm (Fin 5)) ∈ G4 ∧
      ∀ a ∈ G4, ∀ b ∈ G4, a * b ∈ G4 ∧ a⁻¹ ∈ G4) ∧
    (Finset.univ.image orbit).card = 3 ∧
    Finset.univ.image orbit = ({{0, 1}, {2, 3}, {4}} : Finset (Finset (Fin 5))) :=
  ⟨G4_subgroup, three_orbits, the_orbits⟩

end Arche.Developments.BurnsideCountingOrbits.Check01
