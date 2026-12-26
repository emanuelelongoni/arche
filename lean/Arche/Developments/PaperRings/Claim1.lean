import Mathlib.Algebra.Ring.Int.Units
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.PaperRings.Claim1

/-!
Certificate for the claim `m1` of `dev.top.choices.classes.paper-rings`, stated in the section
"Eight ways, and what remains of them". The signs `1` and `-1` are the elements of `ℤˣ`.
-/

/-- A sign for each of the three joints: `e₀₁`, `e₁₂` and `e₀₂`. -/
abbrev Signs : Type := ℤˣ × ℤˣ × ℤˣ

/-- The change by `b₀, b₁, b₂`: the signs become `b₀ b₁ e₀₁`, `b₁ b₂ e₁₂` and `b₀ b₂ e₀₂`. -/
def change (b : Fin 3 → ℤˣ) (e : Signs) : Signs :=
  (b 0 * b 1 * e.1, b 1 * b 2 * e.2.1, b 0 * b 2 * e.2.2)

/-- The product `e₀₁ e₁₂ e₀₂`. -/
def product (e : Signs) : ℤˣ := e.1 * e.2.1 * e.2.2

/-- A change does not change the product. -/
theorem product_change (b : Fin 3 → ℤˣ) (e : Signs) : product (change b e) = product e := by
  have h (u : ℤˣ) : u * u = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  calc product (change b e) = (b 0 * b 0) * (b 1 * b 1) * (b 2 * b 2) * product e := by
        simp only [product, change]
        ac_rfl
    _ = product e := by simp only [h, one_mul]

/-- Two families with the same product can be changed into each other. -/
theorem exists_change {e e' : Signs} (h : product e = product e') : ∃ b, change b e = e' := by
  obtain ⟨x, y, z⟩ := e
  obtain ⟨x', y', z'⟩ := e'
  refine ⟨![1, x * x', x * x' * (y * y')], ?_⟩
  revert h
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    rcases Int.units_eq_one_or x' with rfl | rfl <;>
    rcases Int.units_eq_one_or y' with rfl | rfl <;>
    rcases Int.units_eq_one_or z' with rfl | rfl <;> decide

theorem exists_change_iff {e e' : Signs} : (∃ b, change b e = e') ↔ product e = product e' :=
  ⟨fun ⟨b, h⟩ => h ▸ (product_change b e).symm, exists_change⟩

/-- Two families of signs count as the same if one can be changed into the other. -/
def same : Setoid Signs where
  r e e' := ∃ b, change b e = e'
  iseqv :=
    { refl := fun _ => exists_change_iff.2 rfl
      symm := fun h => exists_change_iff.2 (exists_change_iff.1 h).symm
      trans := fun h k => exists_change_iff.2 ((exists_change_iff.1 h).trans
        (exists_change_iff.1 k)) }

/-- The class of a family is known from the product, and both products occur. -/
noncomputable def classes : Quotient same ≃ ℤˣ :=
  Equiv.ofBijective (Quotient.lift product fun _ _ h => exists_change_iff.1 h)
    ⟨fun p q => Quotient.inductionOn₂ p q fun _ _ h => Quotient.sound (exists_change h),
      fun u => ⟨Quotient.mk _ (u, 1, 1), by simp [product]⟩⟩

/-- The claim `m1`. -/
theorem certificate :
    -- there are 8 families of signs
    Nat.card Signs = 8 ∧
    -- the product does not change
    (∀ b e, product (change b e) = product e) ∧
    -- two families can be changed into each other exactly if they have the same product
    (∀ e e' : Signs, (∃ b, change b e = e') ↔ product e = product e') ∧
    -- there are exactly 2 classes
    Nat.card (Quotient same) = 2 ∧
    -- all signs can be made 1 exactly if the product is 1
    ∀ e : Signs, (∃ b, change b e = (1, 1, 1)) ↔ product e = 1 := by
  refine ⟨?_, product_change, fun _ _ => exists_change_iff, ?_, fun e => exists_change_iff⟩
  · simp [Nat.card_eq_fintype_card]
  · rw [Nat.card_congr classes, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Arche.Developments.PaperRings.Claim1
