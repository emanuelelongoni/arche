import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm

namespace Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Size

open Equiv

/-- A faithful action supported on Q fits inside the symmetric group on Q. -/
theorem bound {n : ℕ} {G : Type*} [Group G] [Fintype G]
    (f : G →* Perm (Fin n)) (inj : Function.Injective f) (Q : Finset (Fin n))
    (h : ∀ g, (f g).supportFinset ⊆ Q) :
    Fintype.card G ≤ Nat.factorial Q.card := by
  have lift (g : G) : ∃ t : Perm Q, Perm.ofSubtype t = f g :=
    Perm.mem_range_ofSubtype_iff.mpr (h g)
  choose t ht using lift
  have hi : Function.Injective t := by
    intro a b e
    apply inj
    rw [← ht a, ← ht b, e]
  simpa only [Fintype.card_perm, Fintype.card_coe] using Fintype.card_le_of_injective t hi

end Arche.Lessons.Astra.PermutationsSecondLaneTwo2.Size
