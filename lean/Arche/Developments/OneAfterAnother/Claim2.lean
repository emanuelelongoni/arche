import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.products.arrows.one-after-another`, stated in the section
"Arrows that are not maps". A relation from `A` to `B` is a predicate `R : A → B → Prop`, and `R a b`
says that the pair `(a, b)` belongs to it.
-/

/-- The composite `S ∘ R`: all pairs `(a, c)` with some `b` in the middle. -/
def after {A B C : Type*} (S : B → C → Prop) (R : A → B → Prop) (a : A) (c : C) : Prop :=
  ∃ b, R a b ∧ S b c

open Classical in
/-- The table of a relation from `A` to `B`: rows `B`, columns `A`, and the entry at `(b, a)` is `1` if
`(a, b)` belongs to `R` and `0` otherwise. -/
noncomputable def table {A B : Type*} (R : A → B → Prop) : Matrix B A ℝ :=
  Matrix.of fun b a => if R a b then 1 else 0

/-- Claim `m2`. For relations between finite sets the entry of the matrix product `M(S)M(R)` at `(c, a)`
is the number of `b` with `(a, b)` in `R` and `(b, c)` in `S`, and `(a, c)` belongs to the composite
exactly when this entry is not `0`. -/
theorem certificate {A B C : Type*} [Finite A] [Fintype B] [Finite C]
    (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :
    (table S * table R) c a = Nat.card {b : B // R a b ∧ S b c} ∧
    (after S R a c ↔ (table S * table R) c a ≠ 0) := by
  classical
  have count : (table S * table R) c a = Nat.card {b : B // R a b ∧ S b c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Matrix.mul_apply,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : R a b <;> by_cases k : S b c <;> simp [table, h, k]
  refine ⟨count, ?_⟩
  rw [count, Nat.cast_ne_zero, Nat.card_ne_zero, nonempty_subtype]
  exact ⟨fun h => ⟨h, inferInstance⟩, fun h => h.1⟩

end Arche.Developments.OneAfterAnother.Claim2
