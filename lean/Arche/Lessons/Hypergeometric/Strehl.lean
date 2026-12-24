import Arche.Lessons.Hypergeometric.Franel
import Arche.Lessons.Hypergeometric.Saalschuetz

namespace Arche.Lessons.Hypergeometric.Strehl
open Finset SharedB

/-- The term of the inner sum for fixed `j`. -/
private def term (n j k : ℕ) : ℕ :=
  n.choose k * (n+k).choose k * k.choose j ^ 2 * (2*j).choose k

/-- Step 1. Insert the formula for the sums of cubes and exchange the sums. -/
private lemma exchange (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k * (n+k).choose k * ∑ j ∈ range (k+1), k.choose j ^ 3 =
      ∑ j ∈ range (n+1), ∑ k ∈ Ico j (n+1), term n j k := by
  have wide : ∀ k ∈ range (n+1),
      n.choose k * (n+k).choose k * ∑ j ∈ range (k+1), k.choose j ^ 3 =
        ∑ j ∈ range (n+1), term n j k := by
    intro k hk
    rw [(Franel.franel k).1, mul_sum]
    calc _ = ∑ j ∈ range (k+1), term n j k := sum_congr rfl fun j _ => by rw [term]; ring
      _ = _ := by
        apply sum_subset (range_subset_range.mpr (mem_range.mp hk))
        intro j _ hj
        have : k < j := by simpa using hj
        simp [term, Nat.choose_eq_zero_of_lt this]
  rw [sum_congr rfl wide, sum_comm]
  apply sum_congr rfl
  intro j _
  symm
  apply sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
  intro k hk hk'
  have : k < j := by simp only [mem_range, mem_Ico] at hk hk'; omega
  simp [term, Nat.choose_eq_zero_of_lt this]

/-- The factor in front of the series in Step 2. -/
private def front (n j : ℕ) : ℚ :=
  (n+j).factorial * (2*j).factorial / (j.factorial ^ 4 * (n-j).factorial)

/-- The term of the hypergeometric series in Step 2. -/
private def series (n j i : ℕ) : ℚ :=
  rise ((n:ℚ)+j+1) i * rise ((j:ℚ)-n) i * rise (-(j:ℚ)) i /
    (rise ((j:ℚ)+1) i * rise 1 i * i.factorial)

private lemma fact (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero

/-- Step 2, the reciprocal factorials: `(-p)_i = (-1)^i p!/(p-i)!` for `i ≤ p`. -/
private lemma falling {p i : ℕ} (h : i ≤ p) :
    rise (-(p:ℚ)) i = (-1)^i * (p.factorial / (p-i).factorial) := by
  rw [rise_neg, Nat.cast_choose ℚ h]
  have := fact i; have := fact (p-i)
  field_simp

/-- Step 2, the rising products with positive numbers. -/
private lemma rising (p i : ℕ) : rise ((p:ℚ)+1) i = (p+i).factorial / p.factorial := by
  rw [eq_div_iff (fact p), mul_comm, rise_nat]

/-- Step 2. The parameters of the series. -/
private lemma parameters {n j i : ℕ} (hj : j ≤ n) (hi : i ≤ j) :
    (term n j (j+i) : ℚ) = front n j * series n j i := by
  have e1 : (j:ℚ)-n = -((n-j : ℕ) : ℚ) := by rw [Nat.cast_sub hj]; ring
  have e2 : (n:ℚ)+j+1 = ((n+j : ℕ) : ℚ)+1 := by push_cast; ring
  rcases le_or_gt i (n-j) with h | h
  · rw [term, front, series, e1, e2, falling h, falling hi, rising, rising, rise_one]
    push_cast [Nat.cast_choose ℚ (show j+i ≤ n by omega),
      Nat.cast_choose ℚ (show j+i ≤ n+(j+i) by omega),
      Nat.cast_choose ℚ (show j ≤ j+i by omega), Nat.cast_choose ℚ (show j+i ≤ 2*j by omega)]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, show 2*j-(j+i) = j-i by omega,
      show n-(j+i) = n-j-i by omega, ← Nat.add_assoc]
    have h1 := fact n; have h2 := fact j; have h3 := fact i; have h4 := fact (j+i)
    have h5 := fact (n-j-i); have h6 := fact (j-i); have h7 := fact (n-j); have h8 := fact (n+j)
    have sign : ((-1:ℚ)^i)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    field_simp
    rw [sign]
  · -- both sides are 0
    rw [term, Nat.choose_eq_zero_of_lt (show n < j+i by omega), series, e1, rise_neg,
      Nat.choose_eq_zero_of_lt h]
    simp

/-- For `i > j` and for `i > n-j` the term with the number `j+i` is 0. -/
private lemma sameRange {n j : ℕ} (hj : j ≤ n) :
    ∑ k ∈ Ico j (n+1), term n j k = ∑ i ∈ range (j+1), term n j (j+i) := by
  rw [sum_Ico_eq_sum_range]
  have a : ∑ i ∈ range (n+1-j), term n j (j+i) = ∑ i ∈ range (n+1), term n j (j+i) := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro i _ hi
    have : n < j+i := by simp only [mem_range] at hi; omega
    simp [term, Nat.choose_eq_zero_of_lt this]
  have b : ∑ i ∈ range (j+1), term n j (j+i) = ∑ i ∈ range (n+1), term n j (j+i) := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro i _ hi
    have : 2*j < j+i := by simp only [mem_range] at hi; omega
    simp [term, Nat.choose_eq_zero_of_lt this]
  rw [a, b]

/-- Step 3. The identity of Pfaff and Saalschütz with `m=j`, `a=n+j+1`, `b=j-n`, `c=1`. -/
private lemma value {n j : ℕ} (hj : j ≤ n) :
    ∑ k ∈ Ico j (n+1), term n j k = n.choose j ^ 2 * (n+j).choose j ^ 2 := by
  have r0 : rise (1-((n:ℚ)+j+1)-(j-n)) j = (-1)^j * ((2*j).factorial / j.factorial) := by
    rw [show 1-((n:ℚ)+j+1)-(j-n) = -((2*j : ℕ) : ℚ) by push_cast; ring,
      falling (show j ≤ 2*j by omega), show 2*j-j = j by omega]
  have r1 : rise (1-((n:ℚ)+j+1)) j = (-1)^j * ((n+j).factorial / n.factorial) := by
    rw [show 1-((n:ℚ)+j+1) = -((n+j : ℕ) : ℚ) by push_cast; ring,
      falling (show j ≤ n+j by omega), Nat.add_sub_cancel]
  have r2 : rise (1-((j:ℚ)-n)) j = n.factorial / (n-j).factorial := by
    rw [show 1-((j:ℚ)-n) = ((n-j : ℕ) : ℚ)+1 by rw [Nat.cast_sub hj]; ring, rising,
      Nat.sub_add_cancel hj]
  have sign : ((-1:ℚ)^j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have key := (Saalschuetz.quotientForm ((n:ℚ)+j+1) (j-n) 1 j (by rw [rise_one]; exact fact j)
    (by rw [r0]; exact mul_ne_zero sign (div_ne_zero (fact _) (fact _)))).2
  have sum : ∑ i ∈ range (j+1), series n j i =
      (n+j).factorial / ((n-j).factorial * (2*j).factorial) := by
    calc _ = ∑ i ∈ range (j+1), rise ((n:ℚ)+j+1) i * rise ((j:ℚ)-n) i * rise (-(j:ℚ)) i /
          (rise 1 i * rise (1+((n:ℚ)+j+1)+(j-n)-1-j) i * i.factorial) :=
          sum_congr rfl fun i _ => by
            rw [series, show 1+((n:ℚ)+j+1)+(j-n)-1-j = j+1 by ring]; ring
      _ = _ := by
        rw [key, r0, r1, r2, rise_one]
        have := fact n; have := fact j; have := fact (n-j); have := fact (2*j)
        field_simp
  have total : (∑ i ∈ range (j+1), (term n j (j+i) : ℚ)) =
      n.choose j ^ 2 * (n+j).choose j ^ 2 := by
    rw [sum_congr rfl fun i hi => parameters hj (Nat.le_of_lt_succ (mem_range.mp hi)),
      ← mul_sum, sum, front, Nat.cast_choose ℚ hj, Nat.cast_choose ℚ (show j ≤ n+j by omega),
      Nat.add_sub_cancel]
    have := fact n; have := fact j; have := fact (n-j); have := fact (2*j)
    field_simp
  rw [sameRange hj]
  exact_mod_cast total

/-- comb.hypergeometric.strehl.proof. -/
theorem strehl (n : ℕ) :
    ∑ k ∈ range (n+1), n.choose k ^ 2 * (n+k).choose k ^ 2 =
      ∑ k ∈ range (n+1), n.choose k * (n+k).choose k * ∑ j ∈ range (k+1), k.choose j ^ 3 := by
  rw [exchange]
  exact sum_congr rfl fun j hj => (value (Nat.le_of_lt_succ (mem_range.mp hj))).symm

end Arche.Lessons.Hypergeometric.Strehl
