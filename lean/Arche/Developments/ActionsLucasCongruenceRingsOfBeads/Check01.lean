import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check01

open AddAction

/-- An arrangement of red and white beads on the four places of the ring. -/
def Arrangement := ZMod 4 → Bool

instance : Fintype Arrangement := inferInstanceAs (Fintype (ZMod 4 → Bool))
instance : DecidableEq Arrangement := inferInstanceAs (DecidableEq (ZMod 4 → Bool))

/-- The turn by `k` places carries the bead at `i` to the place `i + k`. -/
instance : AddAction (ZMod 4) Arrangement where
  vadd k f := fun i => f (i - k)
  zero_vadd f := funext fun i => congrArg f (sub_zero i)
  add_vadd a b f := funext fun i => congrArg f (by
    change i - (a + b) = i - a - b
    exact (sub_sub i a b).symm)

/-- The family of an arrangement, listed. -/
def family (f : Arrangement) : Finset Arrangement := Finset.univ.image fun k : ZMod 4 => k +ᵥ f

lemma coe_family (f : Arrangement) : (family f : Set Arrangement) = orbit (ZMod 4) f := by
  simp [family, orbit]

lemma card_family (f : Arrangement) : Nat.card (orbit (ZMod 4) f) = (family f).card := by
  rw [← coe_family]; simp

lemma count (d : ℕ) : Nat.card {f : Arrangement // Nat.card (orbit (ZMod 4) f) = d} =
    (Finset.univ.filter fun f => (family f).card = d).card := by
  simp only [card_family, Nat.card_eq_fintype_card, Fintype.card_subtype]

instance : DecidableRel (orbitRel (ZMod 4) Arrangement).r := fun f g =>
  decidable_of_iff (f ∈ family g) (by
    rw [← Finset.mem_coe, coe_family]; exact (orbitRel_apply).symm)

/-- Four beads, red or white, on a ring that may be turned: of the sixteen arrangements two lie in
an orbit of one member, two in an orbit of two, twelve in an orbit of four, and there are six
orbits, that is, six different rings. -/
theorem certificate :
    Nat.card Arrangement = 16 ∧
    Nat.card {f : Arrangement // Nat.card (orbit (ZMod 4) f) = 1} = 2 ∧
    Nat.card {f : Arrangement // Nat.card (orbit (ZMod 4) f) = 2} = 2 ∧
    Nat.card {f : Arrangement // Nat.card (orbit (ZMod 4) f) = 4} = 12 ∧
    Nat.card (orbitRel.Quotient (ZMod 4) Arrangement) = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [count]; decide +kernel
  · rw [count]; decide +kernel
  · rw [count]; decide +kernel
  · change Nat.card (Quotient (orbitRel (ZMod 4) Arrangement)) = 6
    rw [Nat.card_eq_fintype_card]; decide +kernel

end Arche.Developments.ActionsLucasCongruenceRingsOfBeads.Check01
