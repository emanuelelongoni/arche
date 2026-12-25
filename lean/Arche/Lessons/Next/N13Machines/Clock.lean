import Arche.Lessons.Next.N13Machines.OneSearch
import Mathlib.Computability.Ackermann

/-! A bound for the time of a program replaces the search. -/
namespace Arche.Lessons.Next.N13Machines.Clock
open Arche.Lessons.MachinesAndEquations.Shared

/-- Step 1: at the time `T x` the machine has stopped, so `f x = u x (T x)`. -/
lemma noSearch {n k : ℕ} {prog : Prog} {f T : (Fin n → ℕ) → ℕ}
    (h : Computes k prog fun x => Part.some (f x)) (hT : Primrec T)
    (hb : ∀ x, ∃ t ≤ T x, (run prog (init x) t).1 = prog.length) : Primrec f := by
  refine ((OneSearch.u_prim h.1 h.2.1).comp Primrec.id hT).of_eq fun x => ?_
  obtain ⟨t, ht, hl⟩ := hb x
  have h0 := (OneSearch.g_zero h.1 x t).mpr hl
  have h1 := ((OneSearch.search h).2 x t h0).2 (T x) ht
  exact Part.mem_some_iff.mp ((OneSearch.search h).2 x (T x) h1).1

/-- x.logic.machines.clock.solution. (a) If a register machine computes `f` and stops for every
`x` after at most `T x` steps with `T` primitive recursive, then `f` is primitive recursive.
(b) The number of steps of a machine that computes Ackermann's function is not bounded by a
primitive recursive function of the input. -/
theorem cert :
    (∀ (n k : ℕ) (prog : Prog) (f T : (Fin n → ℕ) → ℕ),
      Computes k prog (fun x => Part.some (f x)) → Primrec T →
      (∀ x, ∃ t ≤ T x, (run prog (init x) t).1 = prog.length) → Primrec f) ∧
    ∀ (k : ℕ) (prog : Prog),
      Computes k prog (fun x : Fin 2 → ℕ => Part.some (ack (x 0) (x 1))) →
      ¬ ∃ T : (Fin 2 → ℕ) → ℕ, Primrec T ∧
        ∀ x, ∃ t ≤ T x, (run prog (init x) t).1 = prog.length := by
  refine ⟨fun n k prog f T h hT hb => noSearch h hT hb, ?_⟩
  -- Step 2
  rintro k prog h ⟨T, hT, hb⟩
  have hA := noSearch h hT hb
  apply not_primrec₂_ack
  have hp : Primrec fun p : ℕ × ℕ => (![p.1, p.2] : Fin 2 → ℕ) := OneSearch.tuple fun i => by
    fin_cases i
    exacts [Primrec.fst, Primrec.snd]
  exact (hA.comp hp).of_eq fun p => by simp

end Arche.Lessons.Next.N13Machines.Clock
