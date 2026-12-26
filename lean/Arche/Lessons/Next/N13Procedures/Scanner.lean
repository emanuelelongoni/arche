import Arche.Lessons.Next.N13Procedures.Reduction
import Arche.Lessons.Next.N13Procedures.Exceptions

/-! A scanner can report the harmful programs, but it cannot approve the safe ones. -/
namespace Arche.Lessons.Next.N13Procedures.Scanner
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together Reduction

/-- `e` is harmful if `φ e x = 0` for some `x`. -/
def Harmful (e : ℕ) : Prop := ∃ x, φ e x = Part.some 0

/-- `e` is safe if it is not harmful. -/
def Safe (e : ℕ) : Prop := ¬ Harmful e

/-- Step 1, the clock: `e` is harmful if and only if `T (e, x, t) = 1` for some `x` and `t`. -/
theorem harmful_iff (e : ℕ) : Harmful e ↔ ∃ x t, clock ((e, x), t) = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := timed.2.1 e x 0 (Part.eq_some_iff.mp hx)
    exact ⟨x, k, hk k le_rfl⟩
  · rintro ⟨x, t, h⟩
    exact ⟨x, Part.eq_some_iff.mpr (timed.2.2.2.1 e x t 0 h)⟩

/-- Step 1: a search over the inputs and the times, written as one number `z`. -/
theorem harmful_listed : ListSet {e | Harmful e} := by
  have dec : ComputablePred fun n : ℕ =>
      clock ((n.unpair.1, n.unpair.2.unpair.1), n.unpair.2.unpair.2) = 1 := by
    have hu : Computable fun n : ℕ => n.unpair.2.unpair := unpair.comp (snd.comp unpair)
    exact (Primrec.eq.decide.to_comp.comp (timed.1.to_comp.comp
      (((fst.comp unpair).pair (fst.comp hu)).pair (snd.comp hu)))
      (Computable.const 1)).computablePred
  have pairs : ListPairs {p | clock ((p.1, p.2.unpair.1), p.2.unpair.2) = 1} :=
    ((listable _).2.2.mp dec).1
  have eq : {e | Harmful e} =
      {e | ∃ z, (e, z) ∈ {p : ℕ × ℕ | clock ((p.1, p.2.unpair.1), p.2.unpair.2) = 1}} := by
    ext e
    refine (harmful_iff e).trans ⟨?_, ?_⟩
    · rintro ⟨x, t, h⟩
      exact ⟨Nat.pair x t, by simpa using h⟩
    · rintro ⟨z, h⟩
      exact ⟨_, _, h⟩
  rw [eq]
  exact together.2.1 _ pairs

/-- Step 2: `r x` is safe if and only if `x ∉ K`. -/
theorem safe_not_listed : ¬ ListSet {e | Safe e} := by
  obtain ⟨r, hr, yes, no⟩ := Programs.completing 0
  refine not_listed ⟨r, hr, fun x => ⟨?_, fun safe hx => safe ⟨0, yes x hx 0⟩⟩⟩
  rintro hx ⟨y, hy⟩
  rw [no x hx y] at hy
  exact Part.some_ne_none 0 hy.symm

/-- Step 3: if only finitely many safe numbers were missing, the union with them would be a list of
all safe numbers. -/
theorem missed {L : Set ℕ} (hL : ListSet L) (sub : L ⊆ {e | Safe e}) :
    {e | Safe e ∧ e ∉ L}.Infinite := by
  intro fin
  have rest : ListSet {e | Safe e ∧ e ∉ L} :=
    ((listable _).2.2.mp (Exceptions.exceptions_theorem.2.1 _ fin)).1
  have all : L ∪ {e | Safe e ∧ e ∉ L} = {e | Safe e} := by
    ext e
    constructor
    · rintro (h | h)
      · exact sub h
      · exact h.1
    · intro h
      by_cases he : e ∈ L
      · exact Or.inl he
      · exact Or.inr ⟨h, he⟩
  exact safe_not_listed (all ▸ (together.1 _ _ hL rest).1)

/-- logic.procedures.scanner.proof. Parts (a) and (b). -/
theorem scanner :
    (ListSet {e | Harmful e} ∧ ¬ ListSet {e | Safe e}) ∧
    ∀ L : Set ℕ, ListSet L → L ⊆ {e | Safe e} → {e | Safe e ∧ e ∉ L}.Infinite :=
  ⟨⟨harmful_listed, safe_not_listed⟩, fun _ => missed⟩

end Arche.Lessons.Next.N13Procedures.Scanner
