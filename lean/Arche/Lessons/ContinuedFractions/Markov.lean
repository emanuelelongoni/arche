import Arche.Lessons.ContinuedFractions.Pairs
import Arche.Lessons.ContinuedFractions.EverySequence

namespace Arche.Lessons.ContinuedFractions.Markov
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.Error
open Arche.Lessons.ContinuedFractions.Pairs
noncomputable section

/-- `λ_k = α_{k+1} + β_k`. -/
def lam (x : ℝ) (k : ℕ) : ℝ := t x (k+1) + beta x k

/-- A property holds for infinitely many `k`. -/
def Often (P : ℕ → Prop) : Prop := ∀ N, ∃ k, N ≤ k ∧ P k

lemma eight_pos : 0 < √8 := Real.sqrt_pos.mpr (by norm_num)

lemma eight_lt : √8 < 17/6 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma eight_eq : √8 = 2 * √2 := by
  rw [show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

variable {x : ℝ} (h : Irrational x)
include h

/-- Step 1. Infinitely many digits that are at least 3. -/
lemma large_digits (H : Often fun k => 3 ≤ a x k) : Often fun k => √8 < lam x k := by
  intro N
  obtain ⟨k, hk, A⟩ := H (N+1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  refine ⟨k, by omega, ?_⟩
  have A' : (3:ℝ) ≤ a x (k+1) := by exact_mod_cast A
  have := gap h (k+1)
  have := beta_nonneg h k
  have := eight_lt
  unfold lam
  linarith

/-- In a sequence of ones and twos with infinitely many of both, a 2 is followed directly by a 1
infinitely often. -/
lemma two_one (N₀ : ℕ) (le2 : ∀ k, N₀ ≤ k → a x k ≤ 2) (ones : Often fun k => a x k = 1)
    (twos : Often fun k => a x k = 2) : Often fun k => a x k = 2 ∧ a x (k+1) = 1 := by
  classical
  intro N
  obtain ⟨k, hk, A⟩ := twos (N + N₀ + 1)
  have ex : ∃ j, a x (k+j+1) = 1 := by
    obtain ⟨l, hl, B⟩ := ones (k+1)
    exact ⟨l-k-1, by rwa [show k+(l-k-1)+1 = l by omega]⟩
  refine ⟨k + Nat.find ex, by omega, ?_, Nat.find_spec ex⟩
  rcases hj : Nat.find ex with _ | j
  · exact A
  · have ne : a x (k+j+1) ≠ 1 := Nat.find_min ex (by omega)
    have u := le2 (k+j+1) (by omega)
    have l := digit_pos h (k+j)
    change a x (k+j+1) = 2
    omega

/-- Step 2. Twos and ones. -/
lemma twos_and_ones (N₀ : ℕ) (le2 : ∀ k, N₀ ≤ k → a x k ≤ 2) (ones : Often fun k => a x k = 1)
    (twos : Often fun k => a x k = 2) : Often fun k => √8 < lam x k := by
  intro N
  obtain ⟨m, hm, A, B⟩ := two_one h N₀ le2 ones twos (N + N₀ + 4)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m by omega)
  -- here `k = n + 3`
  refine ⟨n+3, by omega, ?_⟩
  have T : t x (n+5) < 2 := by
    have := Int.lt_floor_add_one (t x (n+5))
    have B' : ⌊t x (n+5)⌋ = 1 := B
    rw [B'] at this
    push_cast at this
    linarith
  have T' : 1/2 < 1 / t x (n+5) :=
    one_div_lt_one_div_of_lt (one_pos.trans (large h (n+4))) T
  have S := t_step x (n+4)
  rw [A] at S
  have E := beta_step h (n+2)
  have b1 := beta_lt h n
  have A3 : (a x (n+3) : ℝ) ≤ 2 := by exact_mod_cast le2 (n+3) (by omega)
  have b := beta_pos h (n+2)
  have third : 1/3 < beta x (n+3) := by
    have L : 1 / beta x (n+3) < 3 := by
      change 1 / beta x (n+3) = a x (n+3) + beta x (n+2) at E
      linarith
    rw [div_lt_iff₀ b] at L
    change 1 < 3 * beta x (n+3) at L
    linarith
  have := eight_lt
  change √8 < t x (n+4) + beta x (n+3)
  push_cast at S
  change t x (n+4) = 2 + 1 / t x (n+5) at S
  linarith

/-- Step 3. Only twos. -/
lemma only_twos (N₀ : ℕ) (two : ∀ k, N₀ ≤ k → a x k = 2) : Often fun k => √8 < lam x k := by
  intro N
  have s2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  -- the number whose digits are all 2
  have tail (k : ℕ) (hk : N₀ ≤ k) : t x (k+1) = √2 + 1 := by
    have D := digits
    refine EverySequence.unique (irr h _) (by simpa using irrational_sqrt_two.add_ratCast 1) ?_
    intro n
    rw [digit_tail, two _ (by omega), ← (D.2 0).1, digit_tail, show 0+1+n = n+1 by omega, (D.2 n).2]
  have crit (k : ℕ) (hk : N₀ ≤ k) (b : √2 - 1 < beta x k) : √8 < lam x k := by
    rw [lam, tail k hk, eight_eq]; linarith
  let k := N + N₀
  rcases lt_trichotomy (beta x k) (√2 - 1) with lt | eq | gt
  · refine ⟨k+1, by omega, crit _ (by omega) ?_⟩
    have E := beta_step h k
    rw [two (k+1) (by omega)] at E
    push_cast at E
    have b := beta_pos h k
    rw [div_eq_iff b.ne'] at E
    nlinarith
  · exact absurd eq (beta_ne (by simpa using irrational_sqrt_two.sub_ratCast 1) k)
  · exact ⟨k, by omega, crit _ (by omega) gt⟩

/-- Step 4. One of the three cases must occur. -/
lemma three_cases (H : Often fun k => 2 ≤ a x k) : Often fun k => √8 < lam x k := by
  by_cases c3 : Often fun k => 3 ≤ a x k
  · exact large_digits h c3
  obtain ⟨M, hM⟩ : ∃ M, ∀ k, M ≤ k → a x k ≤ 2 := by
    simp only [Often, not_forall, not_exists, not_and] at c3
    obtain ⟨M, hM⟩ := c3
    exact ⟨M, fun k hk => by have := hM k hk; omega⟩
  have twos : Often fun k => a x k = 2 := fun N => by
    obtain ⟨k, hk, A⟩ := H (N+M)
    exact ⟨k, by omega, le_antisymm (hM k (by omega)) A⟩
  by_cases c1 : Often fun k => a x k = 1
  · exact twos_and_ones h M hM c1 twos
  simp only [Often, not_forall, not_exists, not_and] at c1
  obtain ⟨L, hL⟩ := c1
  refine only_twos h (L+M+1) fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
  have := hL (m+1) (by omega)
  have := hM (m+1) (by omega)
  have := digit_pos h m
  omega

omit h in
/-- nt.continued-fractions.markov.proof. (a) If `a_k ≥ 2` for infinitely many `k`, then infinitely
many fractions are good for the constant `√8`. (b) For `√2` and `c > √8` there are only finitely
many pairs. The last part is the closing sentence of the statement: the constant `√8` is possible
unless all partial quotients are 1 from some place on. -/
theorem markov :
    (∀ x : ℝ, Irrational x → (∀ N, ∃ k, N ≤ k ∧ 2 ≤ a x k) →
      {r : ℚ | |x - r| < 1/(√8 * (r.den:ℝ)^2)}.Infinite) ∧
    (∀ c : ℝ, √8 < c →
      {z : ℤ × ℤ | 1 ≤ z.2 ∧ |√2 - (z.1:ℝ)/z.2| < 1/(c * (z.2:ℝ)^2)}.Finite) ∧
    ∀ x : ℝ, Irrational x → (¬ ∃ N, ∀ k, N ≤ k → a x k = 1) →
      {r : ℚ | |x - r| < 1/(√8 * (r.den:ℝ)^2)}.Infinite := by
  have A : ∀ x : ℝ, Irrational x → (∀ N, ∃ k, N ≤ k ∧ 2 ≤ a x k) →
      {r : ℚ | |x - r| < 1/(√8 * (r.den:ℝ)^2)}.Infinite := fun x h H =>
    fractions_infinite h fun N => by
      obtain ⟨k, hk, g⟩ := three_cases h H N
      exact ⟨k, hk, (good_iff h eight_pos k).mpr g⟩
  refine ⟨A, fun c hc => ?_, fun x h no => A x h fun N => ?_⟩
  · -- Step 5, with the integer `p² - 2 q²`
    exact finite_pairs irrational_sqrt_two 0 2
      (by push_cast; rw [Real.sq_sqrt (by norm_num)]; ring)
      (by push_cast; rw [eight_eq]; ring) eight_pos hc
  · simp only [not_exists, not_forall] at no
    obtain ⟨k, hk, ne⟩ := no (N+1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    have := digit_pos h m
    exact ⟨m+1, by omega, by omega⟩

end
end Arche.Lessons.ContinuedFractions.Markov
