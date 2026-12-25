import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.bases.basis.one-name`: differences of polynomials over
the rational numbers, and the left edge of the table of differences.
-/

open Polynomial

/-- The polynomial `x (x - 1) ... (x - k + 1) / k!`. -/
noncomputable def binom (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℚ))

/-- The difference `p(x + 1) - p(x)` of a polynomial `p`. -/
noncomputable def diff (p : ℚ[X]) : ℚ[X] := p.comp (X + 1) - p

/-- The value of a difference. -/
theorem eval_diff (p : ℚ[X]) (x : ℚ) : (diff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [diff, eval_comp]

/-- The value of `binom k`. -/
theorem eval_binom (k : ℕ) (x : ℚ) :
    (binom k).eval x = (∏ i ∈ Finset.range k, (x - i)) / k.factorial := by
  simp [binom, eval_prod, div_eq_inv_mul]

/-- The differences walk down the list. -/
theorem diff_binom_succ (k : ℕ) : diff (binom (k + 1)) = binom k := by
  refine Polynomial.funext fun x => ?_
  rw [eval_diff, eval_binom, eval_binom, eval_binom, Finset.prod_range_succ',
    Finset.prod_range_succ]
  have h : ∀ i ∈ Finset.range k, x + 1 - ((i + 1 : ℕ) : ℚ) = x - i := fun i _ => by
    push_cast; ring
  rw [Finset.prod_congr rfl h, Nat.factorial_succ]
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The first member is the constant 1. -/
theorem binom_zero : binom 0 = 1 := by simp [binom]

/-- At 0 all members except the first are 0. -/
theorem eval_zero_binom_succ (k : ℕ) : (binom (k + 1)).eval 0 = 0 := by
  rw [eval_binom, Finset.prod_range_succ']
  simp

/-- The difference of a constant is 0. -/
theorem diff_C (a : ℚ) : diff (C a) = 0 := by simp [diff]

/-- A difference has a smaller degree. -/
theorem natDegree_diff_le {d : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ d + 1) :
    (diff p).natDegree ≤ d := by
  by_cases h0 : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, diff_C]
    simp
  · have hne : p ≠ 0 := by
      rintro rfl
      simp at h0
    have ht : diff p = taylor 1 p - p := by simp [diff, taylor_apply]
    have hn : (taylor 1 p) ≠ 0 := fun h => h0 (by rw [← natDegree_taylor p 1, h, natDegree_zero])
    have hd : (taylor 1 p).degree = p.degree := by
      rw [degree_eq_natDegree hn, degree_eq_natDegree hne, natDegree_taylor]
    have hlt := degree_sub_lt_left hd hn (by rw [leadingCoeff_taylor])
    rw [← ht, hd] at hlt
    by_cases hz : diff p = 0
    · simp [hz]
    · have := natDegree_lt_natDegree hz hlt
      omega

/-- If `diff s = p`, then all terms in between cancel. -/
theorem sum_eval {s p : ℚ[X]} (h : diff s = p) (N : ℕ) :
    ∑ n ∈ Finset.range N, p.eval (n : ℚ) = s.eval (N : ℚ) - s.eval 0 := by
  subst h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, eval_diff]
    push_cast
    ring

/-- Two polynomials with the same difference and the same value at 0 are equal. -/
theorem eq_of_diff_eq {p q : ℚ[X]} (hd : diff p = diff q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  refine eq_of_infinite_eval_eq p q
    (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
      fun n => ?_)
  have h1 := sum_eval (s := p) rfl n
  have h2 := sum_eval (s := q) rfl n
  rw [hd] at h1
  change p.eval (n : ℚ) = q.eval (n : ℚ)
  linear_combination h2 - h1 + h0

/-- The difference of a combination is the combination of the differences. -/
theorem diff_sum (s : Finset ℕ) (c : ℕ → ℚ) (f : ℕ → ℚ[X]) :
    diff (∑ k ∈ s, C (c k) * f k) = ∑ k ∈ s, C (c k) * diff (f k) := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_diff, eval_finsetSum, eval_mul, eval_C, ← Finset.sum_sub_distrib, mul_sub]

/-- The coordinates stand on the left edge of the table of differences. -/
theorem eq_sum_binom (d : ℕ) : ∀ p : ℚ[X], p.natDegree ≤ d →
    p = ∑ k ∈ Finset.range (d + 1), C ((diff^[k] p).eval 0) * binom k := by
  induction d with
  | zero =>
    intro p hp
    obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_le_zero hp⟩
    simp [binom_zero]
  | succ d ih =>
    intro p hp
    apply eq_of_diff_eq
    · rw [diff_sum, Finset.sum_range_succ', binom_zero, ← C_1, diff_C, mul_zero, add_zero]
      simp only [diff_binom_succ, Function.iterate_succ_apply]
      exact ih _ (natDegree_diff_le hp)
    · rw [Finset.sum_range_succ', eval_add, eval_finsetSum]
      simp [eval_zero_binom_succ, binom_zero]

/-- The claim `m4`. -/
theorem certificate :
    -- the values of the binomial polynomials and of a difference
    (∀ (k : ℕ) (x : ℚ), (binom k).eval x = (∏ i ∈ Finset.range k, (x - i)) / k.factorial) ∧
    (∀ (p : ℚ[X]) (x : ℚ), (diff p).eval x = p.eval (x + 1) - p.eval x) ∧
    -- the differences walk down the list
    (∀ k : ℕ, 1 ≤ k → diff (binom k) = binom (k - 1)) ∧
    diff (binom 0) = 0 ∧
    -- the coordinates of `p` stand on the left edge of the table of differences
    (∀ (d : ℕ) (p : ℚ[X]), p.natDegree ≤ d →
      p = ∑ k ∈ Finset.range (d + 1), C ((diff^[k] p).eval 0) * binom k) ∧
    -- if the difference of `s` is `p`, then `p(0) + ... + p(N - 1) = s(N) - s(0)`
    (∀ s p : ℚ[X], diff s = p → ∀ N : ℕ,
      ∑ n ∈ Finset.range N, p.eval (n : ℚ) = s.eval (N : ℚ) - s.eval 0) := by
  refine ⟨eval_binom, eval_diff, fun k hk => ?_, ?_, eq_sum_binom, fun s p => sum_eval⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact diff_binom_succ k
  · rw [binom_zero, ← C_1, diff_C]

end Arche.Developments.OneName.Claim4
