import Arche.Lessons.Next.N13Procedures.Reduction

/-! Whether two programs compute the same function can be confirmed in neither direction. -/
namespace Arche.Lessons.Next.N13Procedures.SameFunction
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together Reduction

/-- `c` is a number of the constant function `0`. -/
def Zero (c : ℕ) : Prop := ∀ y, φ c y = Part.some 0

theorem exists_zero : ∃ c, Zero c := by
  obtain ⟨c, hc⟩ := indexOfPart (Computable.const (α := ℕ) 0).partrec
  exact ⟨c, congrFun hc⟩

/-- Step 1: a program that is harmed if the computation of `φ x x` stops. -/
theorem stop_destroys {c : ℕ} (hc : Zero c) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ x, φ (s x) = φ c ↔ ¬ K x := by
  obtain ⟨s, hs, H⟩ := Programs.destroying
  refine ⟨s, hs, fun x => ⟨fun eq hx => ?_, fun hx => funext fun y => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Programs.rings hx
    have h0 := congrFun eq k
    rw [H, ite_eq_right (hk k le_rfl), hc] at h0
    exact Part.some_ne_none 0 h0.symm
  · rw [H, ite_eq_left (Programs.quiet hx y), hc]

/-- Step 2: a program that is completed if the computation of `φ x x` stops. -/
theorem stop_completes {c : ℕ} (hc : Zero c) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ x, φ (r x) ≠ φ c ↔ ¬ K x := by
  obtain ⟨r, hr, yes, no⟩ := Programs.completing 0
  refine ⟨r, hr, fun x => ⟨fun ne hx => ne (funext fun y => ?_), fun hx eq => ?_⟩⟩
  · rw [yes x hx, hc]
  · have h0 := congrFun eq 0
    rw [no x hx, hc] at h0
    exact Part.some_ne_none 0 h0.symm

/-- Step 3: the translation `x ↦ (s x, c)` into a set of pairs, for a property `P` of the pairs. -/
theorem pairs_not_listed {P : Set (ℕ × ℕ)} {c : ℕ} {s : ℕ → ℕ} (hs : Computable s)
    (H : ∀ x, (s x, c) ∈ P ↔ ¬ K x) : ¬ ListPairs P :=
  not_listed (R := {n | n.unpair ∈ P}) ⟨fun x => Nat.pair (s x) c,
    Primrec₂.natPair.to_comp.comp hs (Computable.const c), fun x => by
      simpa using (H x).symm⟩

/-- logic.procedures.same-function.proof. Neither the set of the pairs of equal programs nor the
set of the pairs of different programs is listable. Both remain true if the second member is a fixed
number `c` of the constant function `0`, for the set of the pairs `(e, c)` and also for the set of
their first members. Such numbers `c` exist. -/
theorem same_function :
    ¬ ListPairs {p | φ p.1 = φ p.2} ∧ ¬ ListPairs {p | φ p.1 ≠ φ p.2} ∧
    (∃ c, ∀ y, φ c y = Part.some 0) ∧
    ∀ c, (∀ y, φ c y = Part.some 0) →
      ¬ ListPairs {p | p.2 = c ∧ φ p.1 = φ p.2} ∧ ¬ ListPairs {p | p.2 = c ∧ φ p.1 ≠ φ p.2} ∧
      ¬ ListSet {e | φ e = φ c} ∧ ¬ ListSet {e | φ e ≠ φ c} := by
  obtain ⟨c, hc⟩ := exists_zero
  obtain ⟨s, hs, S⟩ := stop_destroys hc
  obtain ⟨r, hr, R⟩ := stop_completes hc
  refine ⟨pairs_not_listed hs S, pairs_not_listed hr R, ⟨c, hc⟩, fun c hc => ?_⟩
  obtain ⟨s, hs, S⟩ := stop_destroys hc
  obtain ⟨r, hr, R⟩ := stop_completes hc
  exact ⟨pairs_not_listed (c := c) hs fun x => by simpa using S x,
    pairs_not_listed (c := c) hr fun x => by simpa using R x,
    not_listed ⟨s, hs, fun x => (S x).symm⟩, not_listed ⟨r, hr, fun x => (R x).symm⟩⟩

end Arche.Lessons.Next.N13Procedures.SameFunction
