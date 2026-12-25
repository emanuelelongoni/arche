import Arche.Lessons.Next.N13Machines.Shared

/-! Machines with one tape as systems (logic.machines.tape), and simulation. -/
namespace Arche.Lessons.Next.N13Machines.Tape
open Shared Function

/-- logic.machines.tape. A machine with one tape: a finite set `A` of symbols with a blank, a
finite set `Q` of states, and a table. `none` is an empty entry. The direction `true` is right,
`false` is left. -/
structure TapeMachine where
  A : Type
  Q : Type
  finA : Finite A
  finQ : Finite Q
  blank : A
  table : Q → A → Option (A × Bool × Q)

/-- The displacement of the head. -/
def dir (d : Bool) : ℤ := if d then 1 else -1

@[simp] lemma dir_true : dir true = 1 := rfl
@[simp] lemma dir_false : dir false = -1 := rfl
lemma dir_not (d : Bool) : dir (!d) = -dir d := by cases d <;> simp

/-- A configuration: a state, a tape with one cell for each integer, of which all but finitely
many contain the blank, and the place of the head. -/
@[ext] structure Cfg (M : TapeMachine) where
  state : M.Q
  tape : ℤ → M.A
  fin : {n | tape n ≠ M.blank}.Finite
  head : ℤ

/-- The symbol under the head. -/
def Cfg.sym {M : TapeMachine} (c : Cfg M) : M.A := c.tape c.head

lemma fin_update {M : TapeMachine} {T : ℤ → M.A} (h : {n | T n ≠ M.blank}.Finite) (p : ℤ)
    (a : M.A) : {n | update T p a n ≠ M.blank}.Finite := by
  refine (h.insert p).subset fun n hn => ?_
  by_cases e : n = p
  · exact .inl e
  · exact .inr (by simpa [e] using hn)

/-- The step: write, move, change the state. It is undefined if the entry is empty. -/
def step (M : TapeMachine) : Sys (Cfg M) := fun c =>
  (M.table c.state c.sym).map fun e =>
    ⟨e.2.2, update c.tape c.head e.1, fin_update c.fin _ _, c.head + dir e.2.1⟩

lemma step_eq {M : TapeMachine} {c c' : Cfg M} {a : M.A} {d : Bool} {q : M.Q}
    (h : M.table c.state (c.tape c.head) = some (a, d, q)) (hq : c'.state = q)
    (hT : c'.tape = update c.tape c.head a) (hp : c'.head = c.head + dir d) :
    step M c = some c' := by
  simp only [step, Cfg.sym, h, Option.map_some, Option.some.injEq]
  ext1
  exacts [hq.symm, hT.symm, hp.symm]

section
variable {C D : Type*}

/-- `d` is reached from `c`, possibly after no step. -/
def Star (s : Sys C) (c d : C) : Prop := ∃ t, Steps s t c d

/-- `d` is reached from `c` after at least one step. -/
def Plus (s : Sys C) (c d : C) : Prop := ∃ t, 1 ≤ t ∧ Steps s t c d

/-- logic.machines.simulation. `s'` simulates `s` by `r`: each step becomes at least one step,
and the run from the image of a final configuration stops. -/
def Simulates (s : Sys C) (s' : Sys D) (r : C → D) : Prop :=
  (∀ c c', s c = some c' → Plus s' (r c) (r c')) ∧ ∀ c, s c = none → Halts s' (r c)

variable {s : Sys C} {c d e : C}

lemma Star.refl (c : C) : Star s c c := ⟨0, .zero c⟩
lemma Star.trans (h : Star s c d) (k : Star s d e) : Star s c e := by
  obtain ⟨t, h⟩ := h
  obtain ⟨u, k⟩ := k
  exact ⟨_, h.trans k⟩
lemma Star.head (h : s c = some d) (k : Star s d e) : Star s c e :=
  Star.trans ⟨1, .one h⟩ k
lemma Plus.head (h : s c = some d) (k : Star s d e) : Plus s c e := by
  obtain ⟨u, k⟩ := k
  exact ⟨1 + u, by omega, (Steps.one h).trans k⟩
lemma Halts.final (h : s c = none) : Halts s c := ⟨c, 0, .zero c, h⟩
end

end Arche.Lessons.Next.N13Machines.Tape
