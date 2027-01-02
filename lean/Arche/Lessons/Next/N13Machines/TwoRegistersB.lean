import Arche.Lessons.Next.N13Machines.TwoRegisters
import Arche.Lessons.Next.N13Machines.Fractions

/-! Part (b) of logic.machines.two-registers, and the whole theorem. -/
namespace Arche.Lessons.Next.N13Machines.TwoRegistersB
open Shared FracShared TwoRegistersBlocks TwoRegisters
open Arche.Lessons.MachinesAndEquations.Shared (Prog Machine)

/-- Step 3, part (b) of logic.machines.two-registers: part (a) is applied to the list that
logic.machines.fractions gives for the machine. -/
theorem machine_on_two_registers (k : ℕ) (prog : Prog) (hM : Machine k prog) :
    ∃ (prog' : Prog) (p : ℕ) (r : Fin k → ℕ), Machine 2 prog' ∧ p.Prime ∧ (∀ i, (r i).Prime) ∧
      Function.Injective r ∧ (∀ i, r i ≠ p) ∧ ∀ x : ℕ → ℕ,
        (Halts (reg prog) (0, x) ↔ Halts (reg prog') (0, two (p * ∏ i, r i ^ x i) 0)) ∧
        ∀ c, StopsAt (reg prog) (0, x) c → c.1 = prog.length ∧
          StopsAt (reg prog') (0, two (p * ∏ i, r i ^ x i) 0)
            (prog'.length, two (∏ i, r i ^ c.2 i) 0) := by
  obtain ⟨L, p, r, hL, hp, hr, hi, hne, h⟩ := Fractions.fractions k prog hM
  obtain ⟨prog', hM', h'⟩ := list_on_two_registers L hL
  refine ⟨prog', p, r, hM', hp, hr, hi, hne, fun x => ?_⟩
  have pos : 1 ≤ p * ∏ i, r i ^ x i :=
    Nat.mul_pos hp.pos (Finset.prod_pos fun i _ => pow_pos (hr i).pos _)
  obtain ⟨a1, a2⟩ := h' _ pos
  obtain ⟨b1, b2⟩ := h x
  exact ⟨b1.trans a1.symm, fun c hc => ⟨(b2 c hc).1, a2 _ (b2 c hc).2⟩⟩

/-- logic.machines.two-registers.proof. (a) Every finite list of positive fractions runs on a
machine with two registers, started with `n` and `0`. (b) Every machine with `k` registers runs on
a machine with two registers, started with `p * r₁ ^ x₁ * ⋯ * rₖ ^ xₖ` and `0`. -/
theorem two_registers :
    (∀ L : List Frac, Positive L → ∃ prog : Prog, Machine 2 prog ∧ ∀ n, 1 ≤ n →
      (Halts (reg prog) (0, two n 0) ↔ Halts (fracStep L) n) ∧
      ∀ m, StopsAt (fracStep L) n m →
        StopsAt (reg prog) (0, two n 0) (prog.length, two m 0)) ∧
    ∀ (k : ℕ) (prog : Prog), Machine k prog →
      ∃ (prog' : Prog) (p : ℕ) (r : Fin k → ℕ), Machine 2 prog' ∧ p.Prime ∧
        (∀ i, (r i).Prime) ∧ Function.Injective r ∧ (∀ i, r i ≠ p) ∧ ∀ x : ℕ → ℕ,
          (Halts (reg prog) (0, x) ↔ Halts (reg prog') (0, two (p * ∏ i, r i ^ x i) 0)) ∧
          ∀ c, StopsAt (reg prog) (0, x) c → c.1 = prog.length ∧
            StopsAt (reg prog') (0, two (p * ∏ i, r i ^ x i) 0)
              (prog'.length, two (∏ i, r i ^ c.2 i) 0) :=
  ⟨list_on_two_registers, machine_on_two_registers⟩

end Arche.Lessons.Next.N13Machines.TwoRegistersB
