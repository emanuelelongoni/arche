import Arche.Lessons.Category.PairingSchemes
import Mathlib.SetTheory.ZFC.Basic

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim6

/-!
Certificate for the claim `m6` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in "What the code
has and the pair has not", its margin note and "Reading the sets". The first three parts speak of elements
`m`, `n` of any type `α`, and `k(m, n)` is a set of sets of such elements. In the last parts `m` and `n`
are themselves sets, and `k(m, n)` is a set of the same kind: `ZFSet` is Mathlib's model of
Zermelo-Fraenkel set theory.
-/

open Arche.Lessons.Category.PairingSchemes (kuratowskiReadings kuratowskiFaithful)

/-- `k(m, n) = {{m}, {m, n}}` for elements of any type. -/
def k {α : Type*} (m n : α) : Set (Set α) := {{m}, {m, n}}

/-- `k(m, n) = {{m}, {m, n}}` if everything is a set. -/
def kZ (m n : ZFSet) : ZFSet := {{m}, {m, n}}

/-- The number 0 as a set: the empty set. -/
def zero : ZFSet := ∅

/-- The number 1 as a set: `{0}`. -/
def one : ZFSet := {zero}

/-- The number 2 as a set: `{0, 1}`. -/
def two : ZFSet := {zero, one}

/-- `{{0}, {0, 0}}` is `{{0}}`. -/
theorem single : kZ zero zero = {{zero}} := by
  simp [kZ]

/-- The claim `m6`. -/
theorem certificate :
    (∀ {α : Type*} (m n m' n' : α), k m n = k m' n' ↔ m = m' ∧ n = n') ∧
    -- `m` is the only thing that belongs to every element of `k(m, n)`
    (∀ {α : Type*} (m n a : α), (∀ S ∈ k m n, a ∈ S) ↔ a = m) ∧
    -- the things that belong to some element are `m` and `n`
    (∀ {α : Type*} (m n a : α), (∃ S ∈ k m n, a ∈ S) ↔ a = m ∨ a = n) ∧
    -- the same if everything is a set
    (∀ m n m' n' : ZFSet, kZ m n = kZ m' n' ↔ m = m' ∧ n = n') ∧
    -- `k(0, 1) = {1, 2}`, so 1 and 2 are elements of it
    (kZ zero one = {one, two} ∧ one ∈ kZ zero one ∧ two ∈ kZ zero one) ∧
    -- `k(0, 0) = {{0}} = {1}`, and 0 is not an element of it
    (kZ zero zero = {{zero}} ∧ kZ zero zero = {one} ∧ zero ∉ kZ zero zero) := by
  refine ⟨fun m n m' n' => ⟨kuratowskiFaithful m n m' n', ?_⟩,
    fun m n a => (kuratowskiReadings m n a).1, fun m n a => (kuratowskiReadings m n a).2,
    fun m n m' n' => ZFSet.pair_inj, ⟨rfl, ?_, ?_⟩, single, single, ?_⟩
  · rintro ⟨rfl, rfl⟩
    rfl
  · exact ZFSet.mem_pair.2 (Or.inl rfl)
  · exact ZFSet.mem_pair.2 (Or.inr rfl)
  · rw [single, ZFSet.mem_singleton]
    intro h
    have self : zero ∈ ({zero} : ZFSet) := ZFSet.mem_singleton.2 rfl
    rw [← h] at self
    exact ZFSet.notMem_empty zero self

end Arche.Developments.OneNumber.Claim6
