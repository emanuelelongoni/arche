import Mathlib.Algebra.BigOperators.Finprod
import Arche.Lessons.Hypergeometric.Saalschuetz

namespace Arche.Lessons.Hypergeometric.ThreeBinomials
open Finset SharedB

/-- The term with the number `k`. -/
private def L (m n x k : ℕ) : ℚ := m.choose k * n.choose k * (x+m+n-k).choose (m+n)

/-- The series with upper parameters `-m, -n, -x` and lower parameters `1, -x-m-n`. -/
private def S (m n x k : ℕ) : ℚ :=
  rise (-(m:ℚ)) k * rise (-(n:ℚ)) k * rise (-(x:ℚ)) k /
    (rise 1 k * rise (-(x:ℚ)-m-n) k * k.factorial)

private lemma pascalQuotient (n k : ℕ) :
    (n.choose (k+1) : ℚ) * (k+1) = n.choose k * (n-k) := by
  rcases le_or_gt k n with h | h
  · rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq n k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self k))]

/-- The third factor: `binom(N-1,M) N = binom(N,M) (N-M)`. -/
private lemma upperQuotient (N M : ℕ) :
    (N.choose M : ℚ) * (N+1) = (N+1).choose M * (N+1-M) := by
  rcases le_or_gt M (N+1) with h | h
  · have := Nat.choose_mul_succ_eq N M
    rw [show (N:ℚ)+1-M = ((N+1-M : ℕ) : ℚ) by rw [Nat.cast_sub h]; push_cast; rfl]
    exact_mod_cast this
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt ((Nat.lt_succ_self N).trans h)]

/-- The quotient of the neighbouring terms with the numbers `k+1` and `k`, on the left. Written
without fractions it also covers the terms that are 0. -/
private lemma quotientL (n x : ℕ) {m k : ℕ} (h : k < m) :
    L m n x (k+1) * ((k+1)^2 * ((x:ℚ)+m+n-k)) = L m n x k * ((m-k)*(n-k)*(x-k)) := by
  obtain ⟨N, hN⟩ : ∃ N, x+m+n-k = N+1 := ⟨x+m+n-k-1, by omega⟩
  have hN' : x+m+n-(k+1) = N := by omega
  have cast : (x:ℚ)+m+n-k = N+1 := by
    have : x+m+n = N+1+k := by omega
    have : (x:ℚ)+m+n = N+1+k := by exact_mod_cast this
    linarith
  have h1 := pascalQuotient m k
  have h2 := pascalQuotient n k
  have h3 := upperQuotient N (m+n)
  rw [show (N:ℚ)+1-(m+n:ℕ) = x-k by push_cast; linarith] at h3
  rw [L, L, hN, hN', cast]
  calc _ = (m.choose (k+1) * (k+1):ℚ) * (n.choose (k+1) * (k+1)) *
        (N.choose (m+n) * (N+1)) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

/-- The denominators `x+m+n-k` are positive for `k < m`. -/
private lemma positive (n x : ℕ) {m k : ℕ} (h : k < m) : (0:ℚ) < (x:ℚ)+m+n-k := by
  have : (k:ℚ) < m := by exact_mod_cast h
  have := (Nat.cast_nonneg x : (0:ℚ) ≤ x)
  have := (Nat.cast_nonneg n : (0:ℚ) ≤ n)
  linarith

private lemma denominators (n x : ℕ) {m k : ℕ} (h : k ≤ m) :
    rise (1:ℚ) k ≠ 0 ∧ rise (-(x:ℚ)-m-n) k ≠ 0 ∧ (k.factorial : ℚ) ≠ 0 := by
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  refine ⟨by rwa [rise_one], rise_ne_zero.mpr fun i hi e => ?_, hf⟩
  have := positive n x (hi.trans_le h)
  linarith

/-- Step 1. The term with the number `k` in terms of the parameters. -/
private lemma parameters (n x : ℕ) {m k : ℕ} (h : k ≤ m) :
    L m n x k = (x+m+n).choose (m+n) * S m n x k := by
  induction k with
  | zero => simp [L, S]
  | succ k ih =>
    have hk : k < m := h
    have hp := (positive n x hk).ne'
    have hs : (k+1:ℚ) ≠ 0 := by positivity
    obtain ⟨d1, d2, d3⟩ := denominators n x hk.le
    have q := quotientL n x hk
    rw [ih hk.le] at q
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) hp)
    rw [q, S, S, rise_succ, rise_succ, rise_succ, rise_succ, rise_succ, Nat.factorial_succ]
    have hp' : -(x:ℚ)-m-n+k ≠ 0 := by
      intro e; apply hp; linarith
    have ho : (1:ℚ)+k ≠ 0 := by rwa [add_comm]
    push_cast
    field_simp
    ring

/-- Step 2. The value from the identity of Pfaff and Saalschütz with `a=-n`, `b=-x`, `c=1`. -/
private lemma value (m n x : ℕ) :
    ∑ k ∈ range (m+1), L m n x k = (x+m).choose m * (x+n).choose n := by
  rw [sum_congr rfl fun k hk => parameters n x (Nat.le_of_lt_succ (mem_range.mp hk)), ← mul_sum]
  have f (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  -- the four products as quotients of factorials
  have r1 : rise ((1:ℚ)- -n) m = (n+m).factorial / n.factorial := by
    rw [eq_div_iff (f n), mul_comm, ← rise_nat]; congr 2; ring
  have r2 : rise ((1:ℚ)- -x) m = (x+m).factorial / x.factorial := by
    rw [eq_div_iff (f x), mul_comm, ← rise_nat]; congr 2; ring
  have r3 : rise ((1:ℚ)- -n- -x) m = (n+x+m).factorial / (n+x).factorial := by
    rw [eq_div_iff (f _), mul_comm, ← rise_nat (n+x) m]; congr 2; push_cast; ring
  have key := (Saalschuetz.quotientForm (-n:ℚ) (-x) 1 m (by rw [rise_one]; exact f m)
    (by rw [r3]; exact div_ne_zero (f _) (f _))).2
  have terms : ∑ k ∈ range (m+1), S m n x k = rise (1- -(n:ℚ)) m * rise (1- -(x:ℚ)) m /
      (rise 1 m * rise (1- -(n:ℚ)- -(x:ℚ)) m) := by
    rw [← key]
    apply sum_congr rfl
    intro k _
    rw [S, show (1:ℚ)+ -n+ -x-1-m = -x-m-n by ring]
    ring
  rw [terms, r1, r2, r3, rise_one, Nat.cast_choose ℚ (show m+n ≤ x+m+n by omega),
    Nat.cast_choose ℚ (show m ≤ x+m by omega), Nat.cast_choose ℚ (show n ≤ x+n by omega),
    show x+m+n-(m+n) = x by omega, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show n+x+m = x+m+n by omega, show n+m = m+n by omega, show n+x = x+n by omega]
  have := f m; have := f n; have := f x; have := f (m+n); have := f (x+n); have := f (x+m+n)
  field_simp

/-- x.comb.hypergeometric.three-binomials.solution. The parameters of the series, the identity
with the sum over all `k ≥ 0`, and the example `m = n = 1`. -/
theorem threeBinomials (m n x : ℕ) :
    (∀ k ≤ m, (m.choose k * n.choose k * (x+m+n-k).choose (m+n) : ℚ) =
      (x+m+n).choose (m+n) * (rise (-(m:ℚ)) k * rise (-(n:ℚ)) k * rise (-(x:ℚ)) k /
        (rise 1 k * rise (-(x:ℚ)-m-n) k * k.factorial))) ∧
    (∑ᶠ k : ℕ, m.choose k * n.choose k * (x+m+n-k).choose (m+n) =
      (x+m).choose m * (x+n).choose n) ∧
    (x+2).choose 2 + (x+1).choose 2 = (x+1)^2 := by
  have main (m n : ℕ) : ∑ k ∈ range (m+1), m.choose k * n.choose k * (x+m+n-k).choose (m+n) =
      (x+m).choose m * (x+n).choose n := by
    have := value m n x
    simp only [L] at this
    exact_mod_cast this
  refine ⟨fun k hk => parameters n x hk, ?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset (s := range (m+1)), main]
    intro k hk
    by_contra h
    have h : m < k := by simpa using h
    exact hk (by simp [Nat.choose_eq_zero_of_lt h])
  · have := main 1 1
    simp [sum_range_succ] at this
    rw [this]; ring

end Arche.Lessons.Hypergeometric.ThreeBinomials
