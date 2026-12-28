import Arche.Lessons.MachinesAndEquations.Shared
import Mathlib.Tactic

/-! Systems, runs and stopping, for the certificates on machines (logic.machines.system). -/
namespace Arche.Lessons.Next.N13Machines.Shared
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line)

/-- A system: configurations with a partial step. `none` means that the configuration is final. -/
abbrev Sys (C : Type*) := C → Option C

variable {C D : Type*}

/-- `Steps s t c d`: the run from `c` is in `d` after exactly `t` steps, all of them defined. -/
inductive Steps (s : Sys C) : ℕ → C → C → Prop
  | zero (c) : Steps s 0 c c
  | succ {t c d e} : Steps s t c d → s d = some e → Steps s (t + 1) c e

/-- The run from `c` stops in `d` after `t` steps. -/
def StopsIn (s : Sys C) (t : ℕ) (c d : C) : Prop := Steps s t c d ∧ s d = none

/-- The run from `c` stops in `d`. -/
def StopsAt (s : Sys C) (c d : C) : Prop := ∃ t, StopsIn s t c d

/-- The run from `c` stops. -/
def Halts (s : Sys C) (c : C) : Prop := ∃ d, StopsAt s c d

/-- A register machine as a system. The lines are numbered from `0`, and the last line, which says
stop, has the number `prog.length`. -/
def reg (prog : Prog) : Sys (ℕ × (ℕ → ℕ)) := fun c =>
  match prog[c.1]? with
  | none => none
  | some (.inc j a) => some (a, Function.update c.2 j (c.2 j + 1))
  | some (.dec j a b) =>
    if c.2 j = 0 then some (b, c.2) else some (a, Function.update c.2 j (c.2 j - 1))

lemma Steps.trans {s : Sys C} {t u : ℕ} {c d e : C} (h : Steps s t c d) (k : Steps s u d e) :
    Steps s (t + u) c e := by
  induction k with
  | zero => exact h
  | succ _ hs ih => exact (ih h).succ hs

lemma Steps.one {s : Sys C} {c d : C} (h : s c = some d) : Steps s 1 c d := (Steps.zero c).succ h

lemma Steps.unique {s : Sys C} {t : ℕ} {c d e : C} (h : Steps s t c d) (k : Steps s t c e) :
    d = e := by
  induction h generalizing e with
  | zero => cases k; rfl
  | succ _ hs ih =>
    cases k with
    | succ k' hs' => cases ih k'; rw [hs] at hs'; exact Option.some.inj hs'

end Arche.Lessons.Next.N13Machines.Shared
