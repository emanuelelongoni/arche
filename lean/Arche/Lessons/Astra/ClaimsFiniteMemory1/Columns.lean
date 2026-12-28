import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Digits.Defs

namespace Arche.Lessons.Astra.ClaimsFiniteMemory1.Columns

abbrev Letter := Fin 2 × Fin 2 × Fin 2

def value (read : Letter → Fin 2) (w : List Letter) : ℕ :=
  Nat.ofDigits 2 (w.map fun l => (read l).val)

/-- The three notes are the two possible carries and the absorbing state none. -/
def step : Option (Fin 2) → Letter → Option (Fin 2)
  | none, _ => none
  | some c, (a,b,d) =>
    if (a.val + b.val + c.val) % 2 = d.val then
      some ⟨(a.val + b.val + c.val) / 2, by omega⟩
    else none

def machine : DFA Letter (Option (Fin 2)) where
  step := step
  start := some 0
  accept := {some 0}

lemma lost (w : List Letter) : machine.evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma carry (w : List Letter) (c : Fin 2) :
    machine.evalFrom (some c) w = some 0 ↔
      value Prod.fst w + value (fun l => l.2.1) w + c.val = value (fun l => l.2.2) w := by
  induction w generalizing c with
  | nil => change some c = some 0 ↔ 0 + 0 + c.val = 0; simp
  | cons l w ih =>
    rcases l with ⟨a,b,d⟩
    rw [DFA.evalFrom_cons]
    change machine.evalFrom (step (some c) (a,b,d)) w = _ ↔ _
    simp only [step, value, List.map_cons, Nat.ofDigits_cons] at *
    split
    · rw [ih]
      dsimp only
      omega
    · rw [lost]
      simp only [reduceCtorEq, false_iff]
      omega

theorem certificate (w : List Letter) :
    w ∈ machine.accepts ↔ value Prod.fst w + value (fun l => l.2.1) w =
      value (fun l => l.2.2) w := by
  change machine.evalFrom (some 0) w = some 0 ↔ _
  simpa using carry w 0

end Arche.Lessons.Astra.ClaimsFiniteMemory1.Columns
