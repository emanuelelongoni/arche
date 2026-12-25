import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.RecurrenceKnows.Claim4

/-!
Certificate for the claim `m4` of `dev.comb.genfun.solutions.recurrence-knows`, stated in the problems
"A zero comes back" and "Back after six steps". The Fibonacci numbers are `Nat.fib`.
-/

/-- The pair of remainders of two neighbouring Fibonacci numbers. -/
def pair (m n : ℕ) : ZMod m × ZMod m := (Nat.fib n, Nat.fib (n + 1))

/-- The pair at one place determines the pair before it. -/
theorem back {m k l : ℕ} (h : pair m (k + 1) = pair m (l + 1)) : pair m k = pair m l := by
  simp only [pair, Prod.mk.injEq, Nat.fib_add_two, Nat.cast_add] at h ⊢
  exact ⟨by linear_combination h.2 - h.1, h.1⟩

theorem back_to_start {m : ℕ} (k d : ℕ) (h : pair m k = pair m (d + k)) : pair m 0 = pair m d := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (back h)

/-- Every `m ≥ 1` divides a Fibonacci number after the first. -/
theorem zero_comes_back (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ m ∣ Nat.fib n := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, l, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (pair m)
  wlog hkl : k < l generalizing k l
  · exact this l k hne.symm h.symm (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkl.le
  have h0 := congrArg Prod.fst (back_to_start k d h)
  refine ⟨d, by omega, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
  simpa [pair] using h0.symm

theorem least_ten : IsLeast {n | 1 ≤ n ∧ 10 ∣ Nat.fib n} 15 := by
  refine ⟨⟨by norm_num, by decide⟩, fun n hn => ?_⟩
  by_contra hlt
  have key : ∀ n < 15, 1 ≤ n → ¬ 10 ∣ Nat.fib n := by decide
  exact key n (not_le.1 hlt) hn.1 hn.2

/-- After three steps the sign changes. -/
theorem three {A : Type*} [AddCommGroup A] {a : ℕ → A}
    (h : ∀ n, 2 ≤ n → a n = a (n - 1) - a (n - 2)) (n : ℕ) : a (n + 3) = -a n := by
  have h2 : a (n + 2) = a (n + 1) - a n := h (n + 2) (by omega)
  have h3 : a (n + 3) = a (n + 2) - a (n + 1) := h (n + 3) (by omega)
  rw [h3, h2]; abel

open Complex in
/-- The two exponentials in coordinates. -/
theorem exp_eq : exp (I * Real.pi / 3) = 1 / 2 + √3 / 2 * I ∧
    exp (-(I * Real.pi / 3)) = 1 / 2 - √3 / 2 * I := by
  have e : I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
  constructor
  · rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  · rw [e, ← neg_mul, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring

open Complex in
theorem root_iff (z : ℂ) : z ^ 2 - z + 1 = 0 ↔
    z = exp (I * Real.pi / 3) ∨ z = exp (-(I * Real.pi / 3)) := by
  have hs : ((√3 : ℝ) : ℂ) * (√3 : ℝ) = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h : z ^ 2 - z + 1 = (z - exp (I * Real.pi / 3)) * (z - exp (-(I * Real.pi / 3))) := by
    rw [exp_eq.1, exp_eq.2]
    linear_combination (-1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * (√3 : ℝ) * (√3 : ℝ) * I_mul_I
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

open Complex in
/-- The claim `m4`. The second part is over any commutative group, so also for complex numbers. -/
theorem certificate :
    -- a zero comes back
    (∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ m ∣ Nat.fib n) ∧
    IsLeast {n | 1 ≤ n ∧ 10 ∣ Nat.fib n} 15 ∧ Nat.fib 15 = 610 ∧
    -- back after six steps
    (∀ (A : Type*) [AddCommGroup A] (a : ℕ → A), (∀ n, 2 ≤ n → a n = a (n - 1) - a (n - 2)) →
      ∀ n, a (n + 3) = -a n ∧ a (n + 6) = a n) ∧
    -- the roots of `T^2 - T + 1`
    (∀ z : ℂ, z ^ 2 - z + 1 = 0 ↔
      z = exp (I * Real.pi / 3) ∨ z = exp (-(I * Real.pi / 3))) ∧
    exp (I * Real.pi / 3) ≠ exp (-(I * Real.pi / 3)) ∧
    (∀ z : ℂ, z ^ 2 - z + 1 = 0 → ‖z‖ = 1 ∧ z ^ 3 = -1) := by
  refine ⟨zero_comes_back, least_ten, by decide, fun A _ a h n => ⟨three h n, ?_⟩, root_iff, ?_,
    fun z hz => ?_⟩
  · rw [show n + 6 = n + 3 + 3 by ring, three h, three h, neg_neg]
  · rw [exp_eq.1, exp_eq.2]
    intro h
    have := congrArg im h
    simp at this
    have hp : (0 : ℝ) < √3 := by positivity
    linarith
  · have h3 : z ^ 3 = -1 := by linear_combination (z + 1) * hz
    refine ⟨?_, h3⟩
    have : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).1 this

end Arche.Developments.RecurrenceKnows.Claim4
