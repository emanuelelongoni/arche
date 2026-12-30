import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Examples

universe u

theorem m2 {E : Type u} (A B : Set E) (ha : A.ncard = 1) (hb : B.ncard = 1)
    (hd : Disjoint A B) :
    A.ncard = B.ncard ∧ A.ncard ≠ (A ∩ B).ncard ∧ (A ∩ B).ncard ≠ B.ncard := by
  simp [Set.disjoint_iff_inter_eq_empty.mp hd, ha, hb]

theorem m3 {E : Type u} (P : E → Prop) :
    (∀ e ∈ (∅ : Set E), P e) ∧ ¬ (∃ e : E, e ∈ (∅ : Set E)) ∧
    ¬ (∃ e ∈ (∅ : Set E), P e) := by
  simp

def many {E : Type u} [DecidableEq E] (A B : Finset E) : Prop := 4 * (A ∩ B).card ≥ B.card

def manyOf {E : Type u} [DecidableEq E] (A B : Finset E) : Prop := 4 * (A ∩ B).card ≥ A.card

theorem m5 :
    (∀ {E : Type u} [DecidableEq E] (A B : Finset E), many A B ↔ many (A ∩ B) B) ∧
    (let A := ({1} : Finset ℕ); let B := ({1,2,3,4,5} : Finset ℕ)
     ¬ many A B ∧ many A (A ∩ B)) ∧
    (∀ {E : Type u} [DecidableEq E] (A B : Finset E), manyOf A B ↔ manyOf A (A ∩ B)) := by
  refine ⟨?_, by dsimp only [many]; decide, ?_⟩
  · intro E _ A B
    simp [many]
  · intro E _ A B
    simp [manyOf]

end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Examples
