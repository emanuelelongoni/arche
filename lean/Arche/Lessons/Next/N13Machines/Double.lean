import Arche.Lessons.Next.N13Machines.Shift

/-! Doubling takes time, and adding a constant does not. -/
namespace Arche.Lessons.Next.N13Machines.Double
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)
open Shared Function Shift

/-- `n` lines that add `1` to the first register. The last line follows them. -/
def adder (n : ℕ) : Prog := (List.range n).map fun i => .inc 0 (i + 1)

lemma adder_machine (n : ℕ) : Machine 1 (adder n) := by
  intro i hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hi
  have := List.mem_range.mp hm
  simp only [adder, List.length_map, List.length_range]
  omega

lemma adder_steps (n x i : ℕ) (hi : i ≤ n) :
    Steps (reg (adder n)) i (0, start x) (i, start (x + i)) := by
  induction i with
  | zero => exact .zero _
  | succ i ih =>
    refine (ih (by omega)).succ ?_
    have : (adder n)[i]? = some (.inc 0 (i + 1)) := by
      simp [adder, List.getElem?_range (show i < n by omega)]
    simp [reg, this, start, add_assoc]

/-- Step 2: the machine stops with `x + n` after `n` steps. -/
lemma adder_stops (n x : ℕ) : StopsIn (reg (adder n)) n (0, start x) (n, start (x + n)) :=
  ⟨adder_steps n x n le_rfl, by simp [reg, adder]⟩

/-- x.logic.machines.double.solution. (a) A machine that doubles makes more than `x` steps for
every `x`. (b) There is a register machine that stops with `x + 1000` in the first register for
every `x` and makes more than `x` steps only for finitely many `x`. -/
theorem cert :
    (∀ prog : Prog, (∀ x, ∃ d, StopsAt (reg prog) (0, start x) d ∧ d.2 0 = 2 * x) →
      ∀ x t d, StopsIn (reg prog) t (0, start x) d → x < t) ∧
    ∃ k prog, 1 ≤ k ∧ Machine k prog ∧
      (∀ x, ∃ d, StopsAt (reg prog) (0, start x) d ∧ d.2 0 = x + 1000) ∧
      {x | ∃ t d, StopsIn (reg prog) t (0, start x) d ∧ x < t}.Finite := by
  constructor
  · -- Step 1
    intro prog H x t d h
    by_contra hx
    have h' := shift h (by simp [start]; omega)
    rw [up_start] at h'
    obtain ⟨e, ⟨u, he⟩, e1⟩ := H x
    obtain ⟨e', ⟨u', he'⟩, e1'⟩ := H (x + 1)
    rw [end_unique he h] at e1
    rw [end_unique he' h'] at e1'
    have : up d.2 0 = d.2 0 + 1 := by simp [up]
    dsimp only at e1'
    omega
  · refine ⟨1, adder 1000, le_rfl, adder_machine _, fun x => ?_, ?_⟩
    · exact ⟨_, ⟨_, adder_stops 1000 x⟩, by simp [start]⟩
    · refine (Set.finite_lt_nat 1000).subset ?_
      rintro x ⟨t, d, h, hx⟩
      have := time_unique h (adder_stops 1000 x)
      simp only [Set.mem_ofPred_eq]
      omega

end Arche.Lessons.Next.N13Machines.Double
