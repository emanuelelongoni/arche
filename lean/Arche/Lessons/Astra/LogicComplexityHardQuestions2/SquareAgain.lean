import Mathlib

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions2.SquareAgain

open Filter Polynomial
open scoped Topology

inductive Register | N | A | B | C
  deriving DecidableEq

inductive Instruction
  | constant (destination : Register) (value : ℕ)
  | multiply (destination left right : Register)
  | subtract (destination left right : Register)
  | branchZero (tested : Register) (zeroLine nonzeroLine : ℕ)
  | accept

structure State where
  line : ℕ
  registers : Register → ℕ
  memory : ℕ → ℕ
  accepted : Bool

def program : ℕ → Option Instruction
  | 1 => some (.constant .A 2)
  | 2 => some (.constant .B 1)
  | 3 => some (.branchZero .N 7 4)
  | 4 => some (.multiply .A .A .A)
  | 5 => some (.subtract .N .N .B)
  | 6 => some (.branchZero .C 3 3)
  | 7 => some .accept
  | _ => none

def step (s : State) : State :=
  if s.accepted then s else
  match program s.line with
  | none => s
  | some (.constant target value) =>
    { s with line := s.line + 1, registers := Function.update s.registers target value }
  | some (.multiply target left right) =>
    { s with
      line := s.line + 1
      registers := Function.update s.registers target (s.registers left * s.registers right) }
  | some (.subtract target left right) =>
    { s with
      line := s.line + 1
      registers := Function.update s.registers target (s.registers left - s.registers right) }
  | some (.branchZero reg z nz) => { s with line := if s.registers reg = 0 then z else nz }
  | some .accept => { s with accepted := true }

def inputMemory (w : List Bool) (i : ℕ) : ℕ := (w[i]?.getD false).toNat

def initial (w : List Bool) : State :=
  ⟨1, (fun | .N => w.length | _ => 0), inputMemory w, false⟩

def run : ℕ → State → State
  | 0, s => s
  | k + 1, s => step (run k s)

private theorem run_add (s : State) (m n : ℕ) : run (m + n) s = run n (run m s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change step (run (m + n) s) = step (run n (run m s))
    exact congrArg step ih

def tower (j : ℕ) : ℕ := 2 ^ (2 ^ j)

private theorem tower_square (j : ℕ) : tower j * tower j = tower (j + 1) := by
  simp only [tower, ← pow_add, pow_succ (2 : ℕ) j, mul_two]

private def loopState (mem : ℕ → ℕ) (remaining j : ℕ) : State :=
  ⟨3, (fun | .N => remaining | .A => tower j | .B => 1 | .C => 0), mem, false⟩

private theorem init_steps (w : List Bool) :
    run 2 (initial w) = loopState (inputMemory w) w.length 0 := by
  have regs : Function.update (Function.update (initial w).registers Register.A 2) Register.B 1 =
      (loopState (inputMemory w) w.length 0).registers := by
    funext r
    cases r <;> simp [initial, loopState, tower, Function.update]
  simpa [run, step, program, initial, loopState] using regs

private theorem cycle (mem : ℕ → ℕ) (remaining j : ℕ) :
    run 4 (loopState mem (remaining + 1) j) = loopState mem remaining (j + 1) := by
  have regs : Function.update
      (Function.update (loopState mem (remaining + 1) j).registers Register.A (tower (j + 1)))
      Register.N remaining = (loopState mem remaining (j + 1)).registers := by
    funext r
    cases r <;> simp [loopState, Function.update]
  simpa [run, step, program, loopState, tower_square, Function.update] using regs

theorem loop_invariant (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
    run (2 + 4 * j) (initial w) = loopState (inputMemory w) (w.length - j) j := by
  induction j with
  | zero => simpa using init_steps w
  | succ j ih =>
    rw [show 2 + 4 * (j + 1) = (2 + 4 * j) + 4 by omega, run_add, ih (by omega)]
    rw [show w.length - j = (w.length - (j + 1)) + 1 by omega, cycle]

private theorem short_cycle (mem : ℕ → ℕ) (remaining j i : ℕ) (hi : i < 4) :
    (run i (loopState mem (remaining + 1) j)).accepted = false := by
  interval_cases i <;> simp [run, step, program, loopState, Function.update]

private theorem short_exit (mem : ℕ → ℕ) (j i : ℕ) (hi : i < 2) :
    (run i (loopState mem 0 j)).accepted = false := by
  interval_cases i <;> simp [run, step, program, loopState]

def steps (n : ℕ) : ℕ := 4 * n + 4

theorem exact_steps (w : List Bool) :
    (∀ i < steps w.length, (run i (initial w)).accepted = false) ∧
    (run (steps w.length) (initial w)).accepted = true ∧
    (run (steps w.length) (initial w)).registers .A = tower w.length := by
  constructor
  · intro i hi
    have upper : i < 4 * w.length + 4 := hi
    by_cases small : i < 2
    · interval_cases i <;> simp [run, step, program, initial]
    · let j := (i - 2) / 4
      let k := (i - 2) % 4
      have hk : k < 4 := Nat.mod_lt _ (by decide)
      have sum : i = (2 + 4 * j) + k := by
        have h := Nat.mod_add_div (i - 2) 4
        change k + 4 * j = i - 2 at h
        omega
      have jl : j ≤ w.length := by omega
      rw [sum, run_add, loop_invariant w j jl]
      rcases lt_or_eq_of_le jl with lt | eq
      · rw [show w.length - j = (w.length - j - 1) + 1 by omega]
        exact short_cycle _ _ _ _ hk
      · have hk2 : k < 2 := by omega
        rw [eq, Nat.sub_self]
        exact short_exit _ _ _ hk2
  · rw [show steps w.length = (2 + 4 * w.length) + 2 by simp [steps]; omega,
      run_add, loop_invariant w w.length le_rfl, Nat.sub_self]
    simp [run, step, program, loopState]

theorem output_written (w : List Bool) :
    ∃ i < steps w.length,
      ((run i (initial w)).line = 1 ∨ (run i (initial w)).line = 4) ∧
      (run (i + 1) (initial w)).registers .A = tower w.length := by
  cases h : w.length with
  | zero =>
    exact ⟨0, by simp [steps], Or.inl rfl, by simp [run, step, initial, program, h, tower]⟩
  | succ j =>
    refine ⟨(2 + 4 * j) + 1, by simp [steps]; omega, ?_, ?_⟩
    · right
      rw [run_add, loop_invariant w j (by omega), h, show j + 1 - j = 1 by omega]
      simp [run, step, program, loopState]
    · rw [show (2 + 4 * j) + 1 + 1 = (2 + 4 * j) + 2 by omega,
        run_add, loop_invariant w j (by omega), h, show j + 1 - j = 1 by omega]
      simp [run, step, program, loopState, tower_square]

def bitLength (a : ℕ) : ℕ := max 1 a.size

theorem output_length (w : List Bool) :
    bitLength ((run (steps w.length) (initial w)).registers .A) = 2 ^ w.length + 1 := by
  rw [(exact_steps w).2.2, bitLength, tower, Nat.size_pow]
  exact max_eq_right (Nat.succ_le_succ (Nat.zero_le _))

theorem addition_digits (a b : ℕ) :
    bitLength (a + b) ≤ max (bitLength a) (bitLength b) + 1 := by
  let k := max (bitLength a) (bitLength b)
  have sizeA : a.size ≤ k := le_trans (le_max_right 1 _) (le_max_left _ _)
  have sizeB : b.size ≤ k := le_trans (le_max_right 1 _) (le_max_right _ _)
  have ha := Nat.size_le.mp sizeA
  have hb := Nat.size_le.mp sizeB
  have add : a + b < 2 ^ (k + 1) := by
    rw [pow_succ, mul_two]
    omega
  exact max_le (by omega) (Nat.size_le.mpr add)

theorem product_can_double : bitLength (3 * 3) = 2 * bitLength 3 := by decide

private theorem exp_binary (n : ℕ) : Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ]

theorem not_polynomial (p : ℝ[X]) : ∃ n : ℕ, p.eval (5 * n + 4 : ℝ) < (2 : ℝ) ^ n + 1 := by
  let q := p.comp (C (5 / Real.log 2) * X + C 4)
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have input : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const logPos
  have h := q.tendsto_div_exp_atTop.comp input
  have ratio : Tendsto (fun n : ℕ => p.eval (5 * n + 4 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    apply h.congr
    intro n
    change q.eval ((n : ℝ) * Real.log 2) / Real.exp ((n : ℝ) * Real.log 2) =
      p.eval (5 * n + 4 : ℝ) / (2 : ℝ) ^ n
    rw [exp_binary]
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    have eq : 5 / Real.log 2 * ((n : ℝ) * Real.log 2) + 4 = 5 * n + 4 := by
      field_simp [logPos.ne']
    rw [eq]
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ratio).2 _ zero_lt_one).exists
  have beyond := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).1 hn
  exact ⟨n, by linarith⟩

theorem example_claims :
    (∀ w : List Bool,
      (∀ i < 4 * w.length + 4, (run i (initial w)).accepted = false) ∧
      (run (4 * w.length + 4) (initial w)).accepted = true ∧
      (run (4 * w.length + 4) (initial w)).registers .A = 2 ^ (2 ^ w.length) ∧
      bitLength ((run (4 * w.length + 4) (initial w)).registers .A) = 2 ^ w.length + 1 ∧
      ∃ i < 4 * w.length + 4,
        ((run i (initial w)).line = 1 ∨ (run i (initial w)).line = 4) ∧
        (run (i + 1) (initial w)).registers .A = 2 ^ (2 ^ w.length)) ∧
    (∀ p : ℝ[X], ∃ n : ℕ, p.eval (5 * n + 4 : ℝ) < (2 : ℝ) ^ n + 1) ∧
    (∀ a b : ℕ, bitLength (a + b) ≤ max (bitLength a) (bitLength b) + 1) ∧
    bitLength (3 * 3) = 2 * bitLength 3 := by
  refine ⟨?_, not_polynomial, addition_digits, product_can_double⟩
  intro w
  exact ⟨(exact_steps w).1, (exact_steps w).2.1, (exact_steps w).2.2,
    output_length w, output_written w⟩

end Arche.Lessons.Astra.LogicComplexityHardQuestions2.SquareAgain
