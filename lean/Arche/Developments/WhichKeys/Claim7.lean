import Mathlib.Order.Lattice
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim7
universe u v

/-!
Certificate for the claim `m7` of `dev.alg.structures.homomorphisms.which-keys`, stated in the
section "Going back".
-/

/-- The numbers 1, 2, 3, 6. -/
def four : Finset ℕ := {1, 2, 3, 6}

/-- `r` is a partial order on the elements of `X`. -/
def IsOrder (r : ℕ → ℕ → Prop) (X : Finset ℕ) : Prop :=
  (∀ x ∈ X, r x x) ∧ (∀ x ∈ X, ∀ y ∈ X, r x y → r y x → x = y) ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, r x y → r y z → r x z

/-- `m` is the greatest lower bound of `x` and `y` in `X`: it lies below both, and everything in `X`
that lies below both lies below it. With the converse of `r` this is the least upper bound. -/
def IsMeet (r : ℕ → ℕ → Prop) (X : Finset ℕ) (x y m : ℕ) : Prop :=
  m ∈ X ∧ r m x ∧ r m y ∧ ∀ z ∈ X, r z x → r z y → r z m

/-- `X` with the order `r` is a lattice. -/
def IsLatticeOn (r : ℕ → ℕ → Prop) (X : Finset ℕ) : Prop :=
  IsOrder r X ∧ ∀ x ∈ X, ∀ y ∈ X, (∃ m ∈ X, IsMeet r X x y m) ∧
    ∃ m ∈ X, IsMeet (fun a b => r b a) X x y m

/-- The claim `m7`. -/
theorem certificate :
    -- if `x` divides `y`, then `x ≤ y`
    (∀ x ∈ four, ∀ y ∈ four, x ∣ y → x ≤ y) ∧
    -- `x ≤ y` and `x` does not divide `y`: only for the pair 2, 3
    (∀ x ∈ four, ∀ y ∈ four, (x ≤ y ∧ ¬ x ∣ y) ↔ (x = 2 ∧ y = 3)) ∧
    -- both orders are lattices
    IsLatticeOn (· ∣ ·) four ∧ IsLatticeOn (· ≤ ·) four ∧
    -- the greatest lower bound of 2 and 3 is 1 in the first and 2 in the second, and nothing else
    (∀ m, IsMeet (· ∣ ·) four 2 3 m ↔ m = 1) ∧ (∀ m, IsMeet (· ≤ ·) four 2 3 m ↔ m = 2) ∧
    -- so the identity does not respect the greatest lower bounds
    (¬ ∀ x ∈ four, ∀ y ∈ four, ∀ m,
      IsMeet (· ∣ ·) four x y m → IsMeet (· ≤ ·) four (id x) (id y) (id m)) ∧
    -- in a lattice `x ≤ y` says that the greatest lower bound of `x` and `y` is `x`
    (∀ (L : Type u) [Lattice L] (x y : L), x ≤ y ↔ x ⊓ y = x) ∧
    -- a map between lattices that respects the greatest lower bounds respects the order
    ∀ (L : Type u) (M : Type v) [Lattice L] [Lattice M] (f : L → M),
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) → ∀ x y, x ≤ y → f x ≤ f y := by
  have h1 : ∀ m, IsMeet (· ∣ ·) four 2 3 m ↔ m = 1 := by
    have h : ∀ m ∈ four, IsMeet (· ∣ ·) four 2 3 m ↔ m = 1 := by unfold IsMeet; decide
    exact fun m => ⟨fun hm => (h m hm.1).1 hm, fun hm => (h m (hm ▸ by decide)).2 hm⟩
  have h2 : ∀ m, IsMeet (· ≤ ·) four 2 3 m ↔ m = 2 := by
    have h : ∀ m ∈ four, IsMeet (· ≤ ·) four 2 3 m ↔ m = 2 := by unfold IsMeet; decide
    exact fun m => ⟨fun hm => (h m hm.1).1 hm, fun hm => (h m (hm ▸ by decide)).2 hm⟩
  refine ⟨by decide, by decide, by unfold IsLatticeOn IsOrder IsMeet; decide,
    by unfold IsLatticeOn IsOrder IsMeet; decide, h1, h2, fun h => ?_,
    fun L _ x y => inf_eq_left.symm, fun L M _ _ f h x y hxy => ?_⟩
  · exact absurd ((h2 1).1 (h 2 (by decide) 3 (by decide) 1 ((h1 1).2 rfl))) (by decide)
  · rw [← inf_eq_left, ← h, inf_eq_left.2 hxy]

end Arche.Developments.WhichKeys.Claim7
