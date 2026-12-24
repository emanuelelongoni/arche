import Mathlib.RingTheory.Binomial
import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.Vandermonde
open Finset SharedB

variable {K : Type*} [Field K] [CharZero K]

/-- Rising products as binomial coefficients with an arbitrary upper number:
`(x-j+1)_j / j! = binom(x,j)`. -/
private lemma binomial (x : K) (j : ℕ) :
    rise (x-j+1) j / j.factorial = Ring.choose x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (j+1 : K) * Ring.choose x (j+1) = Ring.choose x j * (x-j) := by
      simpa [nsmul_eq_mul] using Ring.choose_smul_choose x (Nat.le_succ j)
    have hj : (j+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have hf : (j.factorial : K) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    apply mul_left_cancel₀ hj
    rw [h, ← ih, rise_succ', Nat.factorial_succ]
    push_cast
    rw [show x - (j+1) + 1 + 1 = x - j + 1 by ring]
    field_simp
    ring

/-- Step 1, first translation: `(-1)^k (b)_k / k! = binom(-b,k)`. -/
private lemma first (b : K) (k : ℕ) :
    (-1)^k * rise b k / k.factorial = Ring.choose (-b) k := by
  rw [← binomial, ← rise_reflect]
  congr 2; ring

/-- Step 1, second translation: `(c+k)_{m-k} / (m-k)! = binom(c+m-1,m-k)`. -/
private lemma second (c : K) {m k : ℕ} (h : k ≤ m) :
    rise (c+k) (m-k) / (m-k).factorial = Ring.choose (c+m-1) (m-k) := by
  rw [← binomial, Nat.cast_sub h]
  congr 2; ring

/-- Step 1. Part (a). -/
private lemma polynomialForm (b c : K) (m : ℕ) :
    ∑ k ∈ range (m+1), (-1)^k * m.choose k * rise b k * rise (c+k) (m-k) =
      rise (c-b) m := by
  have hm : (m.factorial : K) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  apply mul_right_cancel₀ (inv_ne_zero hm)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  -- the left side of (a) divided by m!
  have left : (∑ k ∈ range (m+1), (-1)^k * m.choose k * rise b k * rise (c+k) (m-k)) /
      m.factorial = ∑ k ∈ range (m+1), Ring.choose (-b) k * Ring.choose (c+m-1) (m-k) := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    have hk : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [← first, ← second c hk, Nat.cast_choose K hk]
    field_simp
  -- comb.count.vandermonde (c)
  have cited : ∑ k ∈ range (m+1), Ring.choose (-b) k * Ring.choose (c+m-1) (m-k) =
      Ring.choose (-b + (c+m-1)) m := by
    rw [Ring.add_choose_eq m (Commute.all _ _),
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => Ring.choose (-b) i * Ring.choose (c+m-1) j)]
  rw [left, cited, ← binomial]
  congr 2; ring

/-- comb.hypergeometric.vandermonde.proof. Both parts, over a field of characteristic 0.
The denominators in (b) are not 0. -/
theorem vandermonde (m : ℕ) (b c : K) :
    (∑ k ∈ range (m+1), (-1)^k * m.choose k * rise b k * rise (c+k) (m-k) = rise (c-b) m) ∧
    ((∀ i < m, c ≠ -(i:K)) → (∀ k ≤ m, rise c k * k.factorial ≠ 0) ∧
      ∑ k ∈ range (m+1), rise (-(m:K)) k * rise b k / (rise c k * k.factorial) =
        rise (c-b) m / rise c m) := by
  refine ⟨polynomialForm b c m, fun hc => ?_⟩
  -- Step 2
  have hc := rise_ne_zero.mpr hc
  refine ⟨fun k hk => mul_ne_zero
    (left_ne_zero_of_mul (rise_split c hk ▸ hc)) (by exact_mod_cast k.factorial_ne_zero), ?_⟩
  rw [← polynomialForm b c m, sum_div]
  apply sum_congr rfl
  intro k hk
  have split := rise_split c (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [split] at hc ⊢
  have h1 := left_ne_zero_of_mul hc
  have h2 := right_ne_zero_of_mul hc
  have hf : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [rise_neg]
  field_simp

end Arche.Lessons.Hypergeometric.Vandermonde
