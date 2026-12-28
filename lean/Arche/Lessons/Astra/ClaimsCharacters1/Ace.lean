import Mathlib

/-! Average over the exchanges themselves, then split into constants and
the subspace with sum zero. Compute the scalar on that subspace directly. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Ace
open Finset

variable {n : ℕ}

/-- Conditional on any current position, each ordered pair of distinct
places has probability 1/(n(n-1)). Each exchange occurs in both orders. -/
def step (f : Fin n → ℝ) (x : Fin n) :=
  (∑ i : Fin n, ∑ j ∈ univ.erase i, f (Equiv.swap i j x)) / (n * ((n : ℝ) - 1))

/-- The position of the ace starts at the given top place. The swap is
its own inverse, so the mass arriving at x comes from the swapped x. -/
def probability (top : Fin n) : ℕ → Fin n → ℝ
  | 0 => fun x => if x = top then 1 else 0
  | k+1 => step (probability top k)

lemma swapValue (f : Fin n → ℝ) (x i j : Fin n) :
    f (Equiv.swap i j x) = f x + (if i = x then f j - f x else 0) +
      (if j = x then f i - f x else 0) := by
  by_cases hi : i = x <;> by_cases hj : j = x <;>
    simp [Equiv.swap_apply_def, hi, hj, Ne.symm]

lemma average (f : Fin n → ℝ) (x : Fin n) :
    step f x = (n * ((n : ℝ) - 1) * f x + 2 * ((∑ i, f i) - n * f x)) /
      (n * ((n : ℝ) - 1)) := by
  unfold step
  congr 1
  simp_rw [sum_erase_eq_sub (mem_univ _), Equiv.swap_self]
  simp_rw [swapValue, sum_sub_distrib, sum_add_distrib]
  simp
  ring

/-- Constants are fixed and the entire zero-sum pattern is scaled. -/
lemma scalar (hn : 3 ≤ n) (u r : ℝ) (g : Fin n → ℝ) (hg : ∑ i, g i = 0) (x : Fin n) :
    step (fun i => u + g i * r) x = u + g x * (r * ((n - 3 : ℝ) / (n - 1))) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [average, sum_add_distrib, ← sum_mul, hg]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma distribution (hn : 3 ≤ n) (top : Fin n) (k : ℕ) (x : Fin n) :
    probability top k x =
      1 / n + ((if x = top then 1 else 0) - 1 / n) * (((n : ℝ) - 3) / (n - 1))^k := by
  induction k generalizing x with
  | zero => simp [probability]
  | succ k ih =>
    rw [probability, funext ih, pow_succ]
    apply scalar hn
    have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [sum_sub_distrib, h0]

theorem certificate :
    (∀ n : ℕ, 3 ≤ n → ∀ (top : Fin n) (k : ℕ),
      probability top k top = 1 / n + (1 - 1 / n) * (((n : ℝ) - 3) / (n - 1))^k) ∧
    (∀ (top : Fin 52) (k : ℕ), probability top k top ≤ 2 / 52 ↔ 99 ≤ k) := by
  constructor
  · intro n hn top k
    simp [distribution hn]
  · intro top k
    rw [distribution (by decide : 3 ≤ 52)]
    norm_num
    constructor
    · intro h
      by_contra! hk
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 49 / 51)
        (by norm_num) (by omega : k ≤ 98)
      norm_num at hp
      linarith
    · intro hk
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 49 / 51)
        (by norm_num) hk
      norm_num at hp
      linarith

end Arche.Lessons.Astra.ClaimsCharacters1.Ace
