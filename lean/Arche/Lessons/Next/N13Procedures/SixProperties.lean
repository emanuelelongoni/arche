import Arche.Lessons.Next.N13Procedures.SeenInPart
import Arche.Lessons.Next.N13Procedures.Scanner
import Arche.Lessons.Next.N13Procedures.SameFunction

/-! Six properties of the computed function, and only one of them can be confirmed by waiting. -/
namespace Arche.Lessons.Next.N13Procedures.SixProperties
open Undecidable.Universal Undecidable.Halting Together SeenInPart SameFunction

/-- The set of the numbers whose function has the property `P`. -/
def Having (P : (ℕ →. ℕ) → Prop) : Set ℕ := {e | P (φ e)}

/-- Each such set depends only on the function that is computed. -/
theorem invariant (P : (ℕ →. ℕ) → Prop) (e e' : ℕ) (eq : φ e = φ e') (h : e ∈ Having P) :
    e' ∈ Having P := by
  change P (φ e')
  rw [← eq]
  exact h

/-- More values spoil it: the set contains a number `o` of the function that is defined nowhere, and
not a number `c`. -/
theorem spoiled {P : (ℕ →. ℕ) → Prop} {o c : ℕ} (ho : ∀ y, φ o y = Part.none) (yes : P (φ o))
    (no : ¬ P (φ c)) : ¬ ListSet (Having P) := fun h => by
  have all := everything h (invariant P) ho yes
  exact no (show c ∈ Having P by rw [all]; trivial)

/-- Finitely many values are never enough: the set is not empty, and all its members compute total
functions. -/
theorem never_enough {P : (ℕ →. ℕ) → Prop} {c : ℕ} (yes : P (φ c))
    (total : ∀ e, P (φ e) → ∀ x, (φ e x).Dom) : ¬ ListSet (Having P) := fun h => by
  obtain ⟨e, he, fin, -⟩ := (seen_in_part _ h (invariant P) c yes).2
  have everywhere : {y | (φ e y).Dom} = Set.univ := Set.eq_univ_of_forall (total e he)
  exact Set.infinite_univ (everywhere ▸ fin)

/-- logic.procedures.eg-six-properties. The sets (1) to (6), in this order: the first is listable
and the other five are not. -/
theorem six_properties :
    ListSet {e | ∃ x, φ e x = Part.some 0} ∧
    ¬ ListSet {e | ¬ ∃ x, φ e x = Part.some 0} ∧
    ¬ ListSet {e | ¬ ∀ x, φ e x = Part.some 0} ∧
    ¬ ListSet {e | ¬ ∀ x, (φ e x).Dom} ∧
    ¬ ListSet {e | ∀ x, φ e x = Part.some 0} ∧
    ¬ ListSet {e | ∀ x, (φ e x).Dom} := by
  obtain ⟨o, ho⟩ := exists_nowhere
  obtain ⟨c, hc⟩ := exists_zero
  have c_total : ∀ x, (φ c x).Dom := fun x => by rw [hc x]; trivial
  have o_zero : ∀ x, φ o x ≠ Part.some 0 := fun x h => Part.some_ne_none 0 (h.symm.trans (ho x))
  have o_dom : ∀ x, ¬ (φ o x).Dom := fun x h => by rw [ho x] at h; exact h
  refine ⟨Scanner.scanner.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact spoiled (P := fun f => ¬ ∃ x, f x = Part.some 0) ho
      (fun ⟨x, h⟩ => o_zero x h) (fun h => h ⟨0, hc 0⟩)
  · exact spoiled (P := fun f => ¬ ∀ x, f x = Part.some 0) ho
      (fun h => o_zero 0 (h 0)) (fun h => h hc)
  · exact spoiled (P := fun f => ¬ ∀ x, (f x).Dom) ho
      (fun h => o_dom 0 (h 0)) (fun h => h c_total)
  · exact never_enough (P := fun f => ∀ x, f x = Part.some 0) hc
      (fun e h x => by rw [h x]; trivial)
  · exact never_enough (P := fun f => ∀ x, (f x).Dom) c_total (fun _ h => h)

end Arche.Lessons.Next.N13Procedures.SixProperties
