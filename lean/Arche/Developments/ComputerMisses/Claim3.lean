import Mathlib.CategoryTheory.FintypeCat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated at "For the finite
sets keep the empty set, {1}, {1,2} and so on". `FintypeCat.{u}` is the category of the finite sets in the universe
`u` with all maps. `ULift` copies a set of numbers into that universe and does nothing else.
-/

open CategoryTheory

universe u

/-- The numbers `k` with `1 ≤ k ≤ n`. -/
abbrev Numbers (n : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 1 n}

/-- The set `{1, …, n}`, an object of the category of finite sets. For `n = 0` it is empty. -/
abbrev upTo (n : ℕ) : FintypeCat.{u} := FintypeCat.of (ULift.{u} (Numbers n))

/-- To be one of the sets `∅`, `{1}`, `{1, 2}`, …. -/
def Kept : ObjectProperty FintypeCat.{u} := fun X => ∃ n : ℕ, X = upTo n

theorem card_upTo (n : ℕ) : Nat.card (upTo.{u} n) = n := by
  change Nat.card (ULift.{u} (Numbers n)) = n
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel]

/-- Isomorphic finite sets have equally many elements. -/
theorem card_eq {X Y : FintypeCat.{u}} (i : X ≅ Y) : Nat.card X = Nat.card Y :=
  Nat.card_congr (FintypeCat.equivEquivIso.symm i)

/-- Every finite set is isomorphic to `{1, …, n}`, where `n` is the number of its elements. -/
theorem reached (X : FintypeCat.{u}) : Nonempty (upTo (Nat.card X) ≅ X) :=
  (Finite.card_eq.mp (card_upTo.{u} (Nat.card X))).map FintypeCat.equivEquivIso

/-- The inclusion of the kept sets, with all maps between them, is full and faithful and reaches everything up to
isomorphism. -/
theorem inclusion_isEquivalence : Kept.{u}.ι.IsEquivalence where
  faithful := inferInstance
  full := inferInstance
  essSurj := ⟨fun X => ⟨⟨upTo (Nat.card X), _, rfl⟩, reached X⟩⟩

/-- Claim `m3`. `Kept.ι` is the inclusion of the full subcategory. The set `{1, …, n}` has `n` elements. If two of
the sets are isomorphic, in the category of finite sets or in the smaller one, then they are equal. -/
theorem certificate :
    Kept.{u}.ι.IsEquivalence ∧
    (∀ n : ℕ, Nat.card (upTo.{u} n) = n) ∧
    (∀ m n : ℕ, Nonempty (upTo.{u} m ≅ upTo n) → m = n) ∧
    ∀ X Y : Kept.{u}.FullSubcategory, Nonempty (X ≅ Y) → X = Y := by
  have only (m n : ℕ) (h : Nonempty (upTo.{u} m ≅ upTo n)) : m = n := by
    obtain ⟨i⟩ := h
    rw [← card_upTo.{u} m, ← card_upTo.{u} n, card_eq i]
  refine ⟨inclusion_isEquivalence, card_upTo, only, ?_⟩
  rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ ⟨i⟩
  obtain rfl := only m n ⟨Kept.ι.mapIso i⟩
  rfl

end Arche.Developments.ComputerMisses.Claim3
