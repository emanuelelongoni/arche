import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic

/-!
# Pairs with the same value

Auxiliary lemmas for `Solymosi.lean` and `FalseEnergy.lean`: the squares of the fibres of a map count
the pairs with the same value, and the inequality of Cauchy and Schwarz bounds them from below.
-/

open Finset

namespace Arche.Lessons.Sumsets.Fibres

variable {α β : Type*} [DecidableEq β]

/-- The number of pairs with the same value is the sum of the squares of the fibres. -/
lemma sum_squares (T : Finset α) (V : Finset β) (f : α → β) (h : ∀ x ∈ T, f x ∈ V) :
    ∑ v ∈ V, #(T.filter fun x => f x = v) ^ 2 = #((T ×ˢ T).filter fun p => f p.1 = f p.2) := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := V)
    (fun p hp => h _ (mem_product.1 (mem_filter.1 hp).1).1)]
  refine sum_congr rfl fun v _ => ?_
  rw [sq, ← card_product]
  congr 1
  ext p
  simp only [mem_product, mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
  · rintro ⟨⟨⟨h1, h3⟩, h2⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3, h2.symm.trans h4⟩

/-- Cauchy and Schwarz: `|T|² ≤ |V| · Σ r(v)²`. -/
lemma cauchy_schwarz (T : Finset α) (V : Finset β) (f : α → β) (h : ∀ x ∈ T, f x ∈ V) :
    #T ^ 2 ≤ #V * ∑ v ∈ V, #(T.filter fun x => f x = v) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := V) h]
  exact sq_sum_le_card_mul_sum_sq

end Arche.Lessons.Sumsets.Fibres
