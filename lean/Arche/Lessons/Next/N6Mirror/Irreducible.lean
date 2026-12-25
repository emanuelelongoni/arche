import Mathlib.Order.UpperLower.Principal
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
The irreducible lower sets of a finite partially ordered set, for part (c) of
`cat.mirror.finite-orders`. Mathlib's `SupIrred` and Birkhoff's theorem are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.Irreducible

universe v

variable {Q : Type v} [PartialOrder Q]

/-- `E` is not empty, and `E = U ∪ V` with lower sets `U`, `V` only if `U = E` or `V = E`. -/
def IsIrreducible (E : LowerSet Q) : Prop :=
  (E : Set Q) ≠ ∅ ∧ ∀ U V : LowerSet Q, (E : Set Q) = (U : Set Q) ∪ V → U = E ∨ V = E

/-- A lower set that contains `q` contains `↓q`. -/
theorem Iic_le {q : Q} {U : LowerSet Q} (hq : q ∈ U) : LowerSet.Iic q ≤ U :=
  fun _ hr => U.lower (LowerSet.mem_Iic_iff.1 hr) hq

/-- `↓q` is irreducible: `q` lies in `U` or in `V`, and this set then contains `↓q`. -/
theorem irreducible_Iic (q : Q) : IsIrreducible (LowerSet.Iic q) := by
  have self : q ∈ (LowerSet.Iic q : Set Q) := LowerSet.mem_Iic_iff.2 le_rfl
  refine ⟨Set.Nonempty.ne_empty ⟨q, self⟩, fun U V e => ?_⟩
  have hU : U ≤ LowerSet.Iic q := fun r hr => e.symm.subset (Or.inl hr)
  have hV : V ≤ LowerSet.Iic q := fun r hr => e.symm.subset (Or.inr hr)
  rcases e.subset self with h | h
  · exact Or.inl (le_antisymm hU (Iic_le h))
  · exact Or.inr (le_antisymm hV (Iic_le h))

/-- In a finite order a lower set is the union of the finitely many `↓q` with `q ∈ E`. -/
theorem exists_union [Finite Q] (E : LowerSet Q) : ∃ s : Finset Q, s.sup LowerSet.Iic = E := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨Finset.univ.filter fun q => q ∈ E,
    le_antisymm (Finset.sup_le fun q hq => Iic_le (Finset.mem_filter.1 hq).2) fun q hq => ?_⟩
  have : LowerSet.Iic q ≤ (Finset.univ.filter fun q => q ∈ E).sup LowerSet.Iic :=
    Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
  exact this (LowerSet.mem_Iic_iff.2 le_rfl)

/-- An irreducible `E` is some `↓q`: take as few `↓q` as possible with union `E`, and split off
one of them. -/
theorem exists_eq_Iic [Finite Q] {E : LowerSet Q} (hE : IsIrreducible E) :
    ∃ q, E = LowerSet.Iic q := by
  classical
  have some : ∃ n, ∃ s : Finset Q, s.card = n ∧ s.sup LowerSet.Iic = E :=
    (exists_union E).elim fun s hs => ⟨_, s, rfl, hs⟩
  obtain ⟨s, hcard, hs⟩ := Nat.find_spec some
  have hne : s.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.1 ?_
    rintro rfl
    exact hE.1 (by rw [← hs, Finset.sup_empty, LowerSet.coe_bot])
  obtain ⟨q, hq⟩ := hne
  -- `E` is the union of `↓q` and of the union of the others
  have split : (E : Set Q) = (LowerSet.Iic q : Set Q) ∪
      ((s.erase q).sup LowerSet.Iic : LowerSet Q) := by
    rw [← LowerSet.coe_sup, ← Finset.sup_insert, Finset.insert_erase hq, hs]
  rcases hE.2 _ _ split with h | h
  · exact ⟨q, h.symm⟩
  · -- the others alone would do, against the choice
    exact absurd ⟨s.erase q, rfl, h⟩
      (Nat.find_min some (hcard ▸ Finset.card_erase_lt_of_mem hq))

/-- `↓q ⊆ ↓q'` if and only if `q ≤ q'`. -/
theorem Iic_le_Iic {q q' : Q} : LowerSet.Iic q ≤ LowerSet.Iic q' ↔ q ≤ q' :=
  ⟨fun h => LowerSet.mem_Iic_iff.1 (h (LowerSet.mem_Iic_iff.2 le_rfl)),
    fun h _ hr => LowerSet.mem_Iic_iff.2 ((LowerSet.mem_Iic_iff.1 hr).trans h)⟩

/-- `↓q = ↓q'` only for `q = q'`. -/
theorem Iic_injective : Function.Injective (LowerSet.Iic : Q → LowerSet Q) := fun _ _ h =>
  le_antisymm (Iic_le_Iic.1 h.le) (Iic_le_Iic.1 h.ge)

end Arche.Lessons.Next.N6Mirror.Irreducible
