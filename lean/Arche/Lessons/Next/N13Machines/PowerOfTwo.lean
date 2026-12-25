import Arche.Lessons.Next.N13Machines.OneRegister

/-! Two registers can recognise the powers of two, and one register cannot. -/
namespace Arche.Lessons.Next.N13Machines.PowerOfTwo
open Shared OneRegister
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)

/-- The nine lines. The register `A` has the number `0` and `B` the number `1`. The lines are
numbered from `0`, so the line `n` of the text is the line `n - 1` here, and `8` is the last. -/
def prog : Prog := [
  .dec 0 1 3,
  .dec 0 2 6,
  .inc 1 0,
  .dec 1 4 7,
  .inc 0 5,
  .dec 1 4 0,
  .dec 1 7 8,
  .inc 0 7]

/-- The contents `a` of `A` and `b` of `B`. -/
def two (a b : ℕ) : ℕ → ℕ := fun i => if i = 0 then a else if i = 1 then b else 0

lemma two_A (a b c : ℕ) : Function.update (two a b) 0 c = two c b := by
  funext i; by_cases h : i = 0 <;> simp [two, h]
lemma two_B (a b c : ℕ) : Function.update (two a b) 1 c = two a c := by
  funext i
  by_cases h : i = 0
  · subst h; simp [two]
  · by_cases h1 : i = 1 <;> simp [two, h, h1]
@[simp] lemma two_0 (a b : ℕ) : two a b 0 = a := rfl
@[simp] lemma two_1 (a b : ℕ) : two a b 1 = b := rfl

/-- Lines 1 to 3 subtract `2` from `A` and add `1` to `B`, `m` times. -/
lemma halve (m : ℕ) : ∀ r b, ∃ t, Steps (reg prog) t (0, two (2 * m + r) b) (0, two r (b + m)) := by
  induction m with
  | zero => exact fun r b => ⟨0, by simpa using Steps.zero _⟩
  | succ m ih =>
    intro r b
    obtain ⟨t, ht⟩ := ih r (b + 1)
    have h1 : reg prog (0, two (2 * (m + 1) + r) b) = some (1, two (2 * m + r + 1) b) := by
      rw [show 2 * (m + 1) + r = 2 * m + r + 1 + 1 by ring]
      simp [reg, prog, two_A]
    have h2 : reg prog (1, two (2 * m + r + 1) b) = some (2, two (2 * m + r) b) := by
      simp [reg, prog, two_A]
    have h3 : reg prog (2, two (2 * m + r) b) = some (0, two (2 * m + r) (b + 1)) := by
      simp [reg, prog, two_B]
    rw [show b + (m + 1) = b + 1 + m by ring]
    exact ⟨_, (((Steps.one h1).succ h2).succ h3).trans ht⟩

/-- Lines 5 and 6 bring the rest of `B` back to `A`. -/
lemma back (m : ℕ) : ∀ a, ∃ t, Steps (reg prog) t (4, two a m) (0, two (a + m + 1) 0) := by
  induction m with
  | zero =>
    intro a
    exact ⟨_, (Steps.one (d := (5, two (a + 1) 0)) (by simp [reg, prog, two_A])).succ
      (by simp [reg, prog])⟩
  | succ m ih =>
    intro a
    obtain ⟨t, ht⟩ := ih (a + 1)
    rw [show a + (m + 1) + 1 = a + 1 + m + 1 by ring]
    exact ⟨_, ((Steps.one (d := (5, two (a + 1) (m + 1))) (by simp [reg, prog, two_A])).succ
      (d := (5, two (a + 1) (m + 1))) (e := (4, two (a + 1) m))
      (by simp [reg, prog, two_B])).trans ht⟩

/-- In line 8 the machine never stops. -/
lemma forever (a b : ℕ) : ¬ Halts (reg prog) (7, two a b) := by
  refine not_halts (fun t => (7, two (a + t) b)) fun t => ?_
  induction t with
  | zero => exact .zero _
  | succ t ih => exact ih.succ (by simp [reg, prog, two_A, add_assoc])

/-- The start `0` never stops. -/
lemma start_zero : ¬ Halts (reg prog) (0, two 0 0) := by
  rw [halts_iff ((Steps.one (d := (3, two 0 0)) (by simp [reg, prog])).succ
    (e := (7, two 0 0)) (by simp [reg, prog]))]
  exact forever _ _

/-- An even number `2m` with `m > 0`: it begins again with `m`. -/
lemma start_even (m : ℕ) :
    Halts (reg prog) (0, two (2 * (m + 1)) 0) ↔ Halts (reg prog) (0, two (m + 1) 0) := by
  obtain ⟨t, ht⟩ := halve (m + 1) 0 0
  obtain ⟨u, hu⟩ := back m 0
  rw [zero_add] at ht hu
  exact halts_iff (((ht.succ (e := (3, two 0 (m + 1))) (by simp [reg, prog])).succ
    (e := (4, two 0 m)) (by simp [reg, prog, two_B])).trans hu)

/-- An odd number `2m + 1`: it stops exactly for `m = 0`. -/
lemma start_odd (m : ℕ) : Halts (reg prog) (0, two (2 * m + 1) 0) ↔ m = 0 := by
  obtain ⟨t, ht⟩ := halve m 1 0
  rw [zero_add] at ht
  rw [halts_iff ((ht.succ (e := (1, two 0 m)) (by simp [reg, prog, two_A])).succ
    (e := (6, two 0 m)) (by simp [reg, prog]))]
  cases m with
  | zero =>
    exact iff_of_true ⟨(8, two 0 0), 1, Steps.one (by simp [reg, prog]), by simp [reg, prog]⟩ rfl
  | succ m =>
    rw [halts_iff (Steps.one (d := (7, two 0 m)) (by simp [reg, prog, two_B]))]
    exact iff_of_false (forever _ _) (by simp)

/-- It stops exactly for the powers of two. -/
theorem stops_iff (x : ℕ) : Halts (reg prog) (0, two x 0) ↔ ∃ n, x = 2 ^ n := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
  · cases m with
    | zero => exact iff_of_false start_zero fun ⟨n, hn⟩ => by have := Nat.two_pow_pos n; omega
    | succ m =>
      rw [start_even, ih _ (by omega)]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n + 1, by rw [hn, pow_succ]; ring⟩
      · rintro ⟨n, hn⟩
        cases n with
        | zero => omega
        | succ n => exact ⟨n, by rw [pow_succ] at hn; omega⟩
  · rw [start_odd]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => simpa using hn
      | succ n => rw [pow_succ] at hn; omega

/-- The powers of two are not eventually periodic. -/
lemma not_periodic : ¬ EventuallyPeriodic {x | ∃ n, x = 2 ^ n} := by
  rintro ⟨N, d, hd, h⟩
  have big : N + d < 2 ^ (N + d) := Nat.lt_two_pow_self
  obtain ⟨n, hn⟩ := (h (2 ^ (N + d)) (by omega)).mp ⟨_, rfl⟩
  -- `x < x + d < 2x`
  have h1 : 2 ^ (N + d) < 2 ^ n := by omega
  have h2 : 2 ^ n < 2 ^ (N + d + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  omega

/-- logic.machines.eg-power-of-two. The nine lines are a machine with two registers that stops
exactly for the powers of two, and no machine with one register does this. -/
theorem power_of_two :
    (Machine 2 prog ∧ ∀ x, Halts (reg prog) (0, two x 0) ↔ ∃ n, x = 2 ^ n) ∧
    ¬ ∃ p, Machine 1 p ∧ Accepted p = {x | ∃ n, x = 2 ^ n} :=
  ⟨⟨by simp [Machine, prog], stops_iff⟩, fun h => not_periodic ((one_register _).mp h)⟩

end Arche.Lessons.Next.N13Machines.PowerOfTwo
