import Arche.Lessons.Next.N9Lost.ResiduesInjective
import Arche.Lessons.Next.N9Lost.Systems

/-!
# Every finite part can be solved

Certificate for `mod.lost.eg-endless`: the equations `y n = e n + 2 y (n + 1)` with `e n = 1` for even `n`
and `e n = 0` for odd `n`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Lost.Endless

open Injective Systems

/-- The right sides `1, 0, 1, 0, …`. -/
def e (n : ℕ) : ℤ := if Even n then 1 else 0

/-- The equation with the number `n`, in a commutative ring. -/
def Eqn {S : Type*} [CommRing S] (y : ℕ → S) (n : ℕ) : Prop := y n = (e n : S) + 2 * y (n + 1)

/-- The first four equations, as they are printed. -/
theorem printed (y : ℕ → ℤ) : (Eqn y 0 ↔ y 0 = 1 + 2 * y 1) ∧ (Eqn y 1 ↔ y 1 = 2 * y 2) ∧
    (Eqn y 2 ↔ y 2 = 1 + 2 * y 3) ∧ (Eqn y 3 ↔ y 3 = 2 * y 4) := by
  simp [Eqn, e, Nat.even_iff]

/-- The value of the unknown `n`, computed backwards in `d` steps from an unknown that is `0`. -/
def back : ℕ → ℕ → ℤ
  | 0, _ => 0
  | d + 1, n => e n + 2 * back d (n + 1)

/-- With `y N = 0` the equations with the numbers below `N` are satisfied. -/
theorem backwards (N n : ℕ) (h : n < N) : Eqn (fun n => back (N - n) n) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  change back (n + d + 1 - n) n = _ + 2 * back (n + d + 1 - (n + 1)) (n + 1)
  rw [show n + d + 1 - n = d + 1 by omega, show n + d + 1 - (n + 1) = d by omega]
  simp [back]

/-- Any finite number of the equations has a solution in whole numbers. -/
theorem finite_part (s : Finset ℕ) : ∃ y : ℕ → ℤ, ∀ n ∈ s, Eqn y n :=
  ⟨_, fun n hn => backwards (s.sup id + 1) n (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩

/-- Two equations together: `3 y_{2k} + 1 = 4 (3 y_{2k+2} + 1)`. -/
theorem two_steps {y : ℕ → ℤ} (h : ∀ n, Eqn y n) (k : ℕ) :
    3 * y (2 * k) + 1 = 4 * (3 * y (2 * (k + 1)) + 1) := by
  have h0 := h (2 * k)
  have h1 := h (2 * k + 1)
  simp only [Eqn, e, even_two_mul, ite_true, Int.cast_one] at h0
  simp only [Eqn, e, Nat.not_even_two_mul_add_one, ite_false, Int.cast_zero, zero_add] at h1
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  linarith

/-- `4 ^ k` divides `3 y_0 + 1`. -/
theorem power {y : ℕ → ℤ} (h : ∀ n, Eqn y n) (k : ℕ) :
    3 * y 0 + 1 = 4 ^ k * (3 * y (2 * k) + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ih, two_steps h, pow_succ, mul_assoc]

/-- There is no solution in whole numbers. -/
theorem no_solution (y : ℕ → ℤ) (h : ∀ n, Eqn y n) : False := by
  have zero : 3 * y 0 + 1 = 0 := by
    by_contra hne
    -- a number other than `0` is not divisible by all powers of `4`
    have hle := Int.le_of_dvd (abs_pos.2 hne)
      ((dvd_abs _ _).2 ⟨_, power h (3 * y 0 + 1).natAbs⟩)
    have hlt : ((3 * y 0 + 1).natAbs : ℤ) < 4 ^ (3 * y 0 + 1).natAbs := by
      exact_mod_cast Nat.lt_pow_self (by norm_num)
    rw [Int.natCast_natAbs] at hlt
    omega
  omega

/-- The solution among the fractions. -/
theorem fractions (n : ℕ) : Eqn (fun n => if Even n then (-1 / 3 : ℚ) else -2 / 3) n := by
  by_cases h : Even n
  · simp only [Eqn, e, h, Nat.even_add_one, not_true, ite_true, ite_false]; norm_num
  · simp only [Eqn, e, h, Nat.even_add_one, not_false_eq_true, ite_true, ite_false]; norm_num

section Ring
variable (S : Type*) [CommRing S]

/-- The row of the equation `n`, in the form `y n - 2 y (n + 1) = e n`, over a commutative ring. -/
def row (n : ℕ) : ℕ →₀ S := Finsupp.single n 1 - Finsupp.single (n + 1) 2

/-- The right sides in the ring `S`. -/
def side (n : ℕ) : S := (e n : S)

variable {S}

theorem solves_iff (y : ℕ → S) : Solves (row S) (side S) y ↔ ∀ n, Eqn y n := by
  refine forall_congr' fun n => ?_
  have : (row S n).sum (fun j a => a • y j) = y n - 2 * y (n + 1) := by
    rw [row, Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]
    simp
  rw [this, Eqn, side, sub_eq_iff_eq_add]

/-- The system is consistent: a combination whose coefficients are not all `0` contains the unknown with
the smallest number in its equations, because this unknown has the coefficient `1`. -/
theorem consistent : Consistent (row S) (side S) := by
  intro c hc
  by_cases h : c = 0
  · rw [h, Finsupp.sum_zero_index]
  · exfalso
    have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.2 h
    let m := c.support.min' hs
    have hm : m ∈ c.support := Finset.min'_mem _ hs
    have e := hc m
    rw [Finsupp.sum, Finset.sum_eq_single m] at e
    · have : row S m m = 1 := by simp [row]
      rw [this, mul_one] at e
      exact Finsupp.mem_support_iff.1 hm e
    · intro n hn hne
      have hmn : m < n := lt_of_le_of_ne (Finset.min'_le _ _ hn) hne.symm
      have : row S n m = 0 := by
        simp [row, hmn.ne', show n + 1 ≠ m by omega]
      rw [this, mul_zero]
    · exact fun h => absurd hm h

end Ring

/-- Modulo every `n ≥ 1` the whole system has a solution, since `ℤ/n` is injective over itself. -/
theorem modulo (n : ℕ) (hn : 1 ≤ n) : ∃ y : ℕ → ZMod n, ∀ k, Eqn y k := by
  have solvable := ((systems.{0, 0, 0, 0, 0} (ZMod n) (ZMod n)).2.out 1 2).1
    (ResiduesInjective.residues_injective.{0} n hn).1
  obtain ⟨y, hy⟩ := solvable ℕ ℕ _ _ consistent
  exact ⟨y, (solves_iff y).1 hy⟩

/-- `mod.lost.eg-endless`.  The equations are `y 0 = 1 + 2 y 1`, `y 1 = 2 y 2`, `y 2 = 1 + 2 y 3`,
`y 3 = 2 y 4` and so on.  Any finite number of them has a solution in whole numbers, and also a solution
modulo every number.  For whole numbers that satisfy all of them `3 y 0 + 1` would be divisible by every
power of `4`, and there are none.  The fractions `-1/3, -2/3, -1/3, …` satisfy all.  The system is
consistent, and so `ℤ` is not injective.  It is consistent over `ℤ/n` too for each `n ≥ 1`, and the whole
system has a solution modulo `n`. -/
theorem endless :
    (∀ n, e (2 * n) = 1 ∧ e (2 * n + 1) = 0) ∧
    (∀ s : Finset ℕ, (∃ y : ℕ → ℤ, ∀ n ∈ s, Eqn y n) ∧
      ∀ N : ℕ, ∃ y : ℕ → ZMod N, ∀ n ∈ s, Eqn y n) ∧
    (∀ y : ℕ → ℤ, (∀ n, Eqn y n) → ∀ k, (4 : ℤ) ^ k ∣ 3 * y 0 + 1) ∧
    (¬ ∃ y : ℕ → ℤ, ∀ n, Eqn y n) ∧
    (∀ n, Eqn (fun n => if Even n then (-1 / 3 : ℚ) else -2 / 3) n) ∧
    ((∀ y : ℕ → ℤ, Solves (row ℤ) (side ℤ) y ↔ ∀ n, Eqn y n) ∧ Consistent (row ℤ) (side ℤ) ∧
      ¬ IsInjective.{0, 0, 0} ℤ ℤ) ∧
    ∀ n : ℕ, 1 ≤ n → Consistent (row (ZMod n)) (side (ZMod n)) ∧
      ∃ y : ℕ → ZMod n, ∀ k, Eqn y k := by
  refine ⟨fun n => by simp [e], fun s => ⟨finite_part s, fun N => ?_⟩,
    fun y h k => ⟨_, power h k⟩, fun ⟨y, h⟩ => no_solution y h, fractions,
    ⟨solves_iff, consistent, fun h => ?_⟩, fun n hn => ⟨consistent, modulo n hn⟩⟩
  · obtain ⟨y, hy⟩ := finite_part s
    refine ⟨fun n => (y n : ZMod N), fun n hn => ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod N) (hy n hn)
    simpa [Eqn] using this
  · have solvable := ((systems.{0, 0, 0, 0, 0} ℤ ℤ).2.out 1 2).1 h
    obtain ⟨y, hy⟩ := solvable ℕ ℕ _ _ consistent
    exact no_solution y ((solves_iff y).1 hy)

end Arche.Lessons.Next.N9Lost.Endless
