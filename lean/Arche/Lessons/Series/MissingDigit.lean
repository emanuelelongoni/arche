import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Series.MissingDigit

/-- The block of admissible integers with k+1 decimal digits. -/
def D (k : ℕ) := (Ico (10^k) (10^(k+1))).filter fun n => 9 ∉ Nat.digits 10 n

def appendDigit (p : ℕ × ℕ) := p.2 + 10*p.1

private lemma next (k : ℕ) :
    D (k+1) = ((D k) ×ˢ range 9).image appendDigit := by
  ext n
  simp only [D, mem_filter, mem_Ico, mem_image, mem_product, mem_range]
  have h : 0 < (10:ℕ)^k := by positivity
  rw [pow_succ 10 (k+1), pow_succ 10 k]
  constructor
  · rintro ⟨⟨hl,hu⟩,hd⟩
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.mem_cons,
      not_or] at hd
    refine ⟨(n/10,n%10), ⟨⟨⟨?_,?_⟩,hd.2⟩,?_⟩, Nat.mod_add_div n 10⟩ <;> simp only <;> omega
  · rintro ⟨⟨m,r⟩,⟨⟨⟨hl,hu⟩,hd⟩,hr⟩,rfl⟩
    change 10^k ≤ m at hl
    change m < 10^k*10 at hu
    change r < 9 at hr
    change 9 ∉ Nat.digits 10 m at hd
    simp only [appendDigit]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    rw [Nat.digits_add 10 (by decide) r m (by omega) (Or.inr (by omega)), List.mem_cons]
    exact not_or.mpr ⟨by omega,hd⟩

private lemma count (k : ℕ) : (D k).card = 8*9^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [next, card_image_of_injOn, card_product, card_range, ih, pow_succ, mul_assoc]
    rintro ⟨m,r⟩ h₁ ⟨n,s⟩ h₂ e
    simp only [mem_coe, mem_product, mem_range, appendDigit] at h₁ h₂ e
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- Zero at excluded indices, including index zero. -/
def term (n : ℕ) : ℝ := if 9 ∉ Nat.digits 10 n then 1/(n:ℝ) else 0

private lemma pos (n : ℕ) : 0 ≤ term n := by
  unfold term
  split <;> positivity

private lemma block (k : ℕ) :
    ∑ i ∈ Ico (10^k) (10^(k+1)), term i ≤ 8*(9/10:ℝ)^k := by
  unfold term
  rw [← sum_filter]
  change ∑ i ∈ D k, 1/(i:ℝ) ≤ _
  calc
    _ ≤ ∑ _i ∈ D k, 1/(10:ℝ)^k := by
      apply sum_le_sum
      intro i hi
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hi).1).1)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, count, div_pow]
      push_cast
      ring

/-- x.ana.series.missing-digit.solution. -/
theorem missingDigit : (∀ n, ∑ i ∈ range n, term i ≤ 80) ∧
    Summable term ∧ ∑' i, term i ≤ 80 := by
  have byLength (k : ℕ) :
      ∑ i ∈ range (10^k), term i ≤ 8 * ∑ j ∈ range k, (9/10:ℝ)^j := by
    induction k with
    | zero => simp [term]
    | succ k ih =>
      rw [← sum_range_add_sum_Ico term (show 10^k ≤ (10:ℕ)^(k+1) by rw [pow_succ]; omega),
        sum_range_succ, mul_add]
      exact add_le_add ih (block k)
  have bound (n : ℕ) : ∑ i ∈ range n, term i ≤ 80 := by
    have hn : n ≤ 10^n := (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_left (by decide) n)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => pos i))
    apply le_trans (byLength n)
    have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num))
    have h := geom.summable.sum_le_tsum (range n) (fun k _ => by positivity)
    rw [geom.tsum_eq] at h
    linarith
  have hs := summable_of_sum_range_le pos bound
  exact ⟨bound, hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall bound)⟩

end Arche.Lessons.Series.MissingDigit
