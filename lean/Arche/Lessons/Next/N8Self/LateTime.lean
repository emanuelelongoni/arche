import Arche.Lessons.Next.N8Self.CaseByCase
import Arche.Lessons.Next.N8Self.SmallNumbers

/-!
# A program that stops at no number

The sentence `ν(v)` for `T = PA` is true in `ℕ` and false in some model of `PA`. There the program `v`
stops, at a time after all numerals.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.LateTime
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.SecondIncompleteness
open Arche.Lessons.Next.N8Self.CaseByCase
open Arche.Lessons.Next.N8Self.SmallNumbers (Lt below compare)

/-- `PA` does not prove `0 = S0`, since it proves only true sentences. -/
lemma pa_bot : ¬ Proves IsAxiom bot := fun h => holds_bot (h.sound N.toInterp N.pa)

/-- If `PA` does not prove `A`, no contradiction follows from `PA` together with `¬A`. -/
lemma no_contradiction {A : Fm Empty 0} (h : ¬ PA A) : ¬ Proves (with_ IsAxiom A.neg) bot := by
  intro c
  refine h ((pa_iff A).2 fun I => ?_)
  by_contra n
  refine holds_bot (I := I) (c.sound I.toInterp ?_)
  rintro B (hB | rfl)
  · exact I.pa B hB
  · exact (I.sat_neg _ _).2 n

/-- Model existence: if no contradiction follows from `T`, all sentences of `T` are true in some
structure. -/
lemma has_model {T : Fm Empty 0 → Prop} (pa : ∀ E, IsAxiom E → T E) (h : ¬ Proves T bot) :
    ∃ M : Mod, ∀ E, T E → M.Holds E := by
  by_contra! n
  exact h ((proves_iff pa _).2.2 fun I hI => by
    obtain ⟨E, h1, h2⟩ := n I
    exact absurd (hI E h1) h2)

/-- `logic.self.false-true-everywhere.witness`, for each function symbol `C` for the clock, and there
is one. There are `v` and a structure `M` in which all axioms of `PA` are true (a `Mod`), such that `ν(v)` is
true in `ℕ` and false in `M`. In `M` there is `t` with `C(v, v, t) ≠ 0`, no such `t` is the value of a
numeral, and `n < t` is true in `M` for each `n` in `ℕ`. So the claim is false that each sentence true
in `ℕ` is true in every structure with the axioms of `PA`. The last line is the paragraph "What is
true": `PA` proves exactly the sentences that are true in all these structures. -/
theorem late_time : (∃ C : Sym 3, Clock C) ∧
    (∀ C : Sym 3, Clock C → ∃ (v : ℕ) (M : Mod), N.Holds (nu C v) ∧ ¬ M.Holds (nu C v) ∧
      (∃ t, M.fn C ![M.num v, M.num v, t] ≠ M.z) ∧
      ∀ t, M.fn C ![M.num v, M.num v, t] ≠ M.z → ∀ n, t ≠ M.num n ∧ Lt (M.num n) t) ∧
    (¬ ∀ A, N.Holds A → ∀ M : Interp, (∀ E, IsAxiom E → M.Holds E) → M.Holds A) ∧
    ∀ A, PA A ↔ ∀ M : Interp, (∀ E, IsAxiom E → M.Holds E) → M.Holds A := by
  have main : ∀ C : Sym 3, Clock C → ∃ (v : ℕ) (M : Mod), N.Holds (nu C v) ∧ ¬ M.Holds (nu C v) ∧
      (∃ t, M.fn C ![M.num v, M.num v, t] ≠ M.z) ∧
      ∀ t, M.fn C ![M.num v, M.num v, t] ≠ M.z → ∀ n, t ≠ M.num n ∧ Lt (M.num n) t := by
    intro C hC
    -- Step 1
    obtain ⟨v, each, true_, whole, -⟩ :=
      (case_by_case.2 C hC).1 IsAxiom (fun _ h => h) canList_pa pa_bot
    obtain ⟨M, hM⟩ := has_model (fun _ h => .inl h) (no_contradiction whole)
    have f : ¬ M.Holds (nu C v) := (M.sat_neg _ _).1 (hM _ (.inr rfl))
    refine ⟨v, M, true_, f, ?_, fun t ht => ?_⟩
    -- Step 2
    · rw [holds_nu] at f; push Not at f; exact f
    · have no : ∀ n, t ≠ M.num n := by
        rintro n rfl
        exact ht ((holds_shows C v n 0 M).1 ((pa_iff _).1 (each n) M))
      refine fun n => ⟨no n, ?_⟩
      rcases compare n t with h | h | h
      · obtain ⟨i, -, h⟩ := below n t h
        exact absurd h (no i)
      · exact absurd h (no n)
      · exact h
  refine ⟨exists_clock, main, fun h => ?_, fun A => ?_⟩
  · obtain ⟨C, hC⟩ := exists_clock
    obtain ⟨v, M, h2, h3, -⟩ := main C hC
    exact h3 (h _ h2 M.toInterp M.pa)
  · exact (pa_iff A).trans ⟨fun h M hM => h ⟨M, hM⟩, fun h I => h I.toInterp I.pa⟩

end Arche.Lessons.Next.N8Self.LateTime
