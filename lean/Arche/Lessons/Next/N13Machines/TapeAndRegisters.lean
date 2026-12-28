import Arche.Lessons.Next.N13Machines.TapeFromRegisters
import Arche.Lessons.Next.N13Machines.RegistersFromTape

/-! A tape and registers can do the same (logic.machines.tape-and-registers). -/
namespace Arche.Lessons.Next.N13Machines.TapeAndRegisters
open Shared Tape
open Arche.Lessons.MachinesAndEquations.Shared (Prog Machine)

/-- logic.machines.tape-and-registers.proof. (a) A register machine with two registers is simulated
by a machine with one tape; the contents are strokes on the two sides of a mark, with the head on
the mark. (b) A machine with one tape is simulated by a register machine with three registers,
for every reading of the symbols as digits `0, …, b - 1` with `b ≥ 2` and the blank as `0`; the
registers contain the numbers on the left and on the right of the head, and `0`. Such a reading
exists. -/
theorem cert :
    (∀ prog : Prog, Machine 2 prog →
      ∃ (M : TapeMachine) (r : ℕ × (ℕ → ℕ) → Cfg M) (stroke mark : M.A),
        stroke ≠ M.blank ∧ mark ≠ M.blank ∧ stroke ≠ mark ∧
        (∀ c, (r c).head = 0 ∧ ∀ n : ℤ, (r c).tape n = if n = 0 then mark else
          if -(c.2 0 : ℤ) ≤ n ∧ n ≤ c.2 1 then stroke else M.blank) ∧
        Simulates (reg prog) (step M) r) ∧
    ∀ M : TapeMachine, Nonempty (RegistersFromTape.Digits M) ∧
      ∀ D : RegistersFromTape.Digits M, ∃ (prog : Prog) (line : M.Q → M.A → ℕ), Machine 3 prog ∧
        Simulates (step M) (reg prog)
          fun c => (line c.state c.sym, RegistersFromTape.contents D c) :=
  ⟨fun prog h => ⟨TapeFromRegisters.machine prog, TapeFromRegisters.image prog, .stroke, .mark,
      TapeFromRegisters.Sym.noConfusion, TapeFromRegisters.Sym.noConfusion,
      TapeFromRegisters.Sym.noConfusion,
      fun _ => ⟨rfl, fun _ => rfl⟩, TapeFromRegisters.simulates prog h⟩,
    fun M => ⟨RegistersFromTape.digits_exist M, RegistersFromTape.simulates M⟩⟩

end Arche.Lessons.Next.N13Machines.TapeAndRegisters
