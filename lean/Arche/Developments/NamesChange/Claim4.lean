import Arche.Lessons.First.W9Series.Cycles
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false

namespace Arche.Developments.NamesChange.Claim4

open Finset Polynomial Equiv Arche.Lessons.First.W9Series
open Cycles (c cyc)

/-!
Certificate for the claim `m4` of `dev.comb.genfun.labelled.names-change`, stated in the problem
"How many cycles on average?".

A cycle of a permutation `σ` is a class of things which `σ` carries into each other, so a fixed
point is a cycle of its own.
-/

/-- `H_n = 1 + 1/2 + ... + 1/n`. -/
def H (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, 1 / (i : ℚ)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / (n + 1) := by
  rw [H, sum_Icc_succ_top (by omega), H]
  push_cast
  rfl

/-- The polynomial `x (x+1) ⋯ (x+n-1)`. -/
noncomputable def p (n : ℕ) : ℤ[X] := ∏ i ∈ range n, ((X : ℤ[X]) + C (i : ℤ))

lemma p_one (n : ℕ) : (p n).eval 1 = n.factorial := by
  induction n with
  | zero => simp [p]
  | succ n ih =>
    rw [p, prod_range_succ, eval_mul, ← p, ih, Nat.factorial_succ]
    simp
    ring

/-- `p'(1) / p(1) = H_n`, by the rule for the derivative of a product. -/
lemma derivative_p_one (n : ℕ) : (((derivative (p n)).eval 1 : ℤ) : ℚ) = n.factorial * H n := by
  induction n with
  | zero => simp [p, H]
  | succ n ih =>
    rw [p, prod_range_succ, ← p, derivative_mul, eval_add, eval_mul, eval_mul, p_one, H_succ,
      Nat.factorial_succ]
    push_cast
    rw [ih]
    simp
    field_simp
    ring

/-- `p'(1)` is the number of all cycles of all permutations together. -/
lemma sum_cycles {P : Type*} [Fintype P] [DecidableEq P] :
    ((∑ σ : Perm P, cyc σ : ℕ) : ℤ) = (derivative (p (Fintype.card P))).eval 1 := by
  classical
  have le (σ : Perm P) : cyc σ ≤ Fintype.card P := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have sorted : ∑ σ : Perm P, cyc σ =
      ∑ k ∈ range (Fintype.card P + 1), c (Fintype.card P) k * k := by
    rw [← sum_fiberwise_of_maps_to (g := cyc) (t := range (Fintype.card P + 1))
      fun σ _ => mem_range_succ_iff.mpr (le σ)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun σ hσ => (mem_filter.mp hσ).2, sum_const, smul_eq_mul,
      ← Cycles.c_eq rfl, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sorted, p, Cycles.rising, derivative_sum, eval_finsetSum]
  push_cast
  exact sum_congr rfl fun k _ => by simp [derivative_X_pow]

/-- The divisors of the numbers from `1` to `n`, sorted by the divisor. -/
lemma sum_divisors (n : ℕ) : ∑ i ∈ Icc 1 n, #i.divisors = ∑ d ∈ Icc 1 n, n / d := by
  have := ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div n
  simp only [ArithmeticFunction.sigma_zero_apply] at this
  exact this

/-- The claim `m4`. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    -- the average number of cycles of a permutation of `n` things
    (∀ {P : Type*} [Fintype P], Fintype.card P = n →
      (∑ᶠ σ : Perm P, (Nat.card (Quotient (Perm.SameCycle.setoid σ)) : ℚ)) / Nat.card (Perm P) =
        ∑ i ∈ Icc 1 n, 1 / (i : ℚ)) ∧
    -- the average number of divisors
    ∑ i ∈ Icc 1 n, 1 / (i : ℚ) - 1 < (∑ i ∈ Icc 1 n, (#i.divisors : ℚ)) / n ∧
    (∑ i ∈ Icc 1 n, (#i.divisors : ℚ)) / n ≤ ∑ i ∈ Icc 1 n, 1 / (i : ℚ) := by
  have pos : (0 : ℚ) < n := by exact_mod_cast hn
  have e : (∑ i ∈ Icc 1 n, (#i.divisors : ℚ)) = ∑ d ∈ Icc 1 n, ((n / d : ℕ) : ℚ) := by
    exact_mod_cast sum_divisors n
  refine ⟨fun {P} _ hP => ?_, ?_, ?_⟩
  · classical
    have s := sum_cycles (P := P)
    rw [hP] at s
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_perm, hP,
      div_eq_iff (by positivity)]
    have := derivative_p_one n
    rw [← s] at this
    push_cast at this
    exact this.trans (mul_comm _ _)
  · rw [e, lt_div_iff₀ pos, sub_mul, sum_mul, one_mul, sub_lt_iff_lt_add]
    have : (n : ℚ) = ∑ _d ∈ Icc 1 n, (1 : ℚ) := by simp
    conv_rhs => rw [this]
    rw [← sum_add_distrib]
    refine sum_lt_sum_of_nonempty ⟨1, by simpa using hn⟩ fun d hd => ?_
    have hd : 0 < d := (mem_Icc.mp hd).1
    rw [one_div_mul_eq_div, div_lt_iff₀ (by exact_mod_cast hd)]
    have := Nat.lt_div_mul_add (a := n) hd
    have h : n < (n / d + 1) * d := by linarith
    exact_mod_cast h
  · rw [e, div_le_iff₀ pos, sum_mul]
    refine sum_le_sum fun d _ => ?_
    rw [one_div_mul_eq_div]
    exact Nat.cast_div_le

end Arche.Developments.NamesChange.Claim4
