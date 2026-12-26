import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation4.Stops
open Arche.Lessons.Undecidable Universal Halting

def atZero (e : ℕ) := (φ e 0).Dom
def somewhere (e : ℕ) := ∃ y, (φ e y).Dom
def everywhere (e : ℕ) := ∀ y, (φ e y).Dom

/-- A single specialization works for all three tests. The equation preserves
the returned value, even though the tests only concern termination. -/
theorem oneTranslation :
    ∃ s : ℕ → ℕ, Computable s ∧ (∀ x y, φ (s x) y = φ x x) ∧
      (∀ x, (K x ↔ atZero (s x)) ∧ (K x ↔ somewhere (s x)) ∧
        (K x ↔ everywhere (s x)) ∧ (¬ K x → ∀ y, ¬ (φ (s x) y).Dom)) ∧
      ¬ ComputablePred atZero ∧ ¬ ComputablePred somewhere ∧ ¬ ComputablePred everywhere := by
  obtain ⟨s,hs,eq⟩ := specializeInput (g := fun x _ => φ x x)
    (universal.comp Computable.fst Computable.fst)
  have spec (x : ℕ) : (K x ↔ atZero (s x)) ∧ (K x ↔ somewhere (s x)) ∧
      (K x ↔ everywhere (s x)) ∧ (¬ K x → ∀ y, ¬ (φ (s x) y).Dom) := by
    simp [K,atZero,somewhere,everywhere,eq]
  have transfer (P : ℕ → Prop) (h : ∀ x, K x ↔ P (s x)) : ¬ ComputablePred P := by
    rintro ⟨d,hp⟩
    exact diagonal (ComputablePred.of_eq (p := fun x => P (s x))
      ⟨fun x => d (s x),hp.comp hs⟩ (fun x => (h x).symm))
  exact ⟨s,hs,eq,spec,transfer _ (fun x => (spec x).1),
    transfer _ (fun x => (spec x).2.1),transfer _ (fun x => (spec x).2.2.1)⟩

end Arche.Lessons.Astra.LogicProceduresComputation4.Stops
