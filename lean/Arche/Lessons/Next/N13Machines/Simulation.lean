import Arche.Lessons.Next.N13Machines.Runs
import Mathlib.Tactic

/-! One system does the work of another (logic.machines.simulation), and why its steps must take
time (logic.machines.false-idle-steps). -/
namespace Arche.Lessons.Next.N13Machines.Simulation
open Arche.Lessons.Next.N13Machines.Shared
open Arche.Lessons.Next.N13Machines.Runs (before after endless le_of_stops)

variable {C D : Type*} {s : Sys C} {s' : Sys D} {r : C → D}

/-- If the run from `x` reaches `y`, then it stops where the run from `y` stops. -/
lemma stopsAt_iff {m : ℕ} {x y e : D} (h : Steps s' m x y) : StopsAt s' x e ↔ StopsAt s' y e := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (le_of_stops ht h)
    exact ⟨u, after h ht.1, ht.2⟩
  · rintro ⟨u, hu⟩
    exact ⟨m + u, h.trans hu.1, hu.2⟩

/-- Step 1. The run from `r c` reaches `r c_t` after at least `t` steps. -/
lemma images (a : ∀ c c', s c = some c' → ∃ m, 1 ≤ m ∧ Steps s' m (r c) (r c'))
    {t : ℕ} {c d : C} (h : Steps s t c d) : ∃ m, t ≤ m ∧ Steps s' m (r c) (r d) := by
  induction h with
  | zero => exact ⟨0, le_rfl, .zero _⟩
  | succ _ hs ih =>
    obtain ⟨m, hm, h1⟩ := ih
    obtain ⟨n, hn, h2⟩ := a _ _ hs
    exact ⟨m + n, by omega, h1.trans h2⟩

/-- logic.machines.simulation.proof. If each step `c ↦ c'` becomes at least one step from `r c` to
`r c'`, and the runs from the images of final configurations stop, then the run from `c` stops if
and only if the run from `r c` stops, and if the first stops in `c*`, then the second stops in the
same configuration as the run from `r c*`. -/
theorem simulation (a : ∀ c c', s c = some c' → ∃ m, 1 ≤ m ∧ Steps s' m (r c) (r c'))
    (b : ∀ c, s c = none → Halts s' (r c)) (c : C) :
    (Halts s c ↔ Halts s' (r c)) ∧
      ∀ d, StopsAt s c d → ∃ e, StopsAt s' (r c) e ∧ StopsAt s' (r d) e := by
  -- Step 2
  have stop : ∀ d, StopsAt s c d → ∃ e, StopsAt s' (r c) e ∧ StopsAt s' (r d) e := by
    rintro d ⟨t, ht, hd⟩
    obtain ⟨m, -, hm⟩ := images a ht
    obtain ⟨e, he⟩ := b d hd
    exact ⟨e, (stopsAt_iff hm).mpr he, he⟩
  -- Step 3
  have never : ¬ Halts s c → ¬ Halts s' (r c) := fun h => endless.mpr fun t => by
    obtain ⟨d, hd⟩ := endless.mp h t
    obtain ⟨m, hm, h1⟩ := images a hd
    exact before h1 hm
  refine ⟨⟨?_, not_imp_not.mp never⟩, stop⟩
  rintro ⟨d, hd⟩
  obtain ⟨e, he, -⟩ := stop d hd
  exact ⟨e, he⟩

/-! ### logic.machines.false-idle-steps -/

/-- The step `n ↦ n + 1`. -/
def up : Sys ℕ := fun n => some (n + 1)

/-- One configuration, which is final. -/
def point : Sys Unit := fun _ => none

lemma up_run (n t : ℕ) : Steps up t n (n + t) := by
  induction t with
  | zero => exact .zero n
  | succ t ih => exact ih.succ rfl

/-- logic.machines.false-idle-steps.witness. For the only map from `ℕ` to a point each step becomes
`0` steps and the second condition is empty, but no run in `ℕ` stops, and the run in the point stops
after `0` steps. So the claim is false. -/
theorem idleSteps :
    ((∀ n n', up n = some n' → Steps point 0 (() : Unit) ()) ∧
      (∀ n, up n ≠ none) ∧ (∀ n, ¬ Halts up n) ∧ StopsIn point 0 () ()) ∧
    ¬ ∀ (C D : Type) (s : Sys C) (s' : Sys D) (r : C → D),
      (∀ c c', s c = some c' → ∃ m, Steps s' m (r c) (r c')) →
      (∀ c, s c = none → Halts s' (r c)) → ∀ c, Halts s c ↔ Halts s' (r c) := by
  have never : ∀ n, ¬ Halts up n := fun n => endless.mpr fun t => ⟨_, up_run n t⟩
  have stop : StopsIn point 0 () () := ⟨.zero _, rfl⟩
  refine ⟨⟨fun _ _ _ => .zero _, fun _ h => (by cases h), never, stop⟩, fun h => ?_⟩
  exact never 0 ((h ℕ Unit up point (fun _ => ()) (fun _ _ _ => ⟨0, .zero _⟩)
    (fun _ h => by cases h) 0).mpr ⟨(), 0, stop⟩)

/-- logic.machines.false-idle-steps.witness, what is true: also when standing still is allowed, the
run from `r c` stops if the run from `c` stops. -/
theorem idleSteps_true (a : ∀ c c', s c = some c' → ∃ m, Steps s' m (r c) (r c'))
    (b : ∀ c, s c = none → Halts s' (r c)) {c : C} (h : Halts s c) : Halts s' (r c) := by
  obtain ⟨d, t, ht, hd⟩ := h
  have reach : ∃ m, Steps s' m (r c) (r d) := by
    clear hd
    induction ht with
    | zero => exact ⟨0, .zero _⟩
    | succ _ hs ih =>
      obtain ⟨m, h1⟩ := ih
      obtain ⟨n, h2⟩ := a _ _ hs
      exact ⟨m + n, h1.trans h2⟩
  obtain ⟨m, hm⟩ := reach
  obtain ⟨e, he⟩ := b d hd
  exact ⟨e, (stopsAt_iff hm).mpr he⟩

/-- The other direction holds as soon as the images of an endless run are not all reached within a
bounded number of steps. -/
theorem idleSteps_converse {c : C}
    (far : ¬ Halts s c → ∀ N, ∃ t d m, Steps s t c d ∧ N ≤ m ∧ Steps s' m (r c) (r d))
    (h : Halts s' (r c)) : Halts s c := by
  by_contra k
  refine endless.mpr (fun N => ?_) h
  obtain ⟨_, _, m, -, hm, h1⟩ := far k N
  exact before h1 hm

end Arche.Lessons.Next.N13Machines.Simulation
