import Mathlib

open Finset
namespace Arche.Lessons.Additive.Brun

private lemma alternating (m r : ℕ) :
    (∑ j ∈ range (r+1), (-1:ℝ)^j * (m+1).choose j) =
      (-1:ℝ)^r * m.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private lemma weight (m r : ℕ) (hr : Even r) :
    (if m = 0 then (1:ℝ) else 0) ≤
      ∑ j ∈ range (r+1), (-1:ℝ)^j * m.choose j := by
  cases m with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp
    · simp
  | succ m =>
    rw [alternating, hr.neg_one_pow, ite_eq_right (Nat.succ_ne_zero m)]
    positivity

def hits (P : Finset ℕ) (n : ℕ) := P.filter fun p => p ∣ n * (n+2)

private lemma count (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (n j : ℕ) :
    ((P.powersetCard j).filter fun D => (∏ p ∈ D, p) ∣ n*(n+2)) =
      (hits P n).powersetCard j := by
  ext D
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hj⟩,hd⟩
    exact ⟨fun p h => mem_filter.mpr ⟨hs h, dvd_trans (dvd_prod_of_mem id h) hd⟩, hj⟩
  · rintro ⟨hs,hj⟩
    exact ⟨⟨fun _ h => (mem_filter.mp (hs h)).1,hj⟩,
      prod_primes_dvd _ (fun p h => (hp p (mem_filter.mp (hs h)).1).prime)
        (fun _ h => (mem_filter.mp (hs h)).2)⟩

/-- nt.additive.brun.proof, step 1. Index squarefree products by their prime subsets. -/
theorem truncated (X P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (r : ℕ) (hr : Even r) :
    ((X.filter fun n => (hits P n).card = 0).card : ℝ) ≤
      ∑ j ∈ range (r+1), ∑ D ∈ P.powersetCard j,
        (-1:ℝ)^j * (X.filter fun n => (∏ p ∈ D, p) ∣ n*(n+2)).card := by
  rw [← sum_boole]
  refine le_trans (sum_le_sum fun n _ => weight (hits P n).card r hr) ?_
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  simp_rw [← card_powersetCard, ← count P hp, ← sum_boole, mul_sum]
  rw [sum_comm]


open Real

private lemma term (T : ℝ) (ht : 0 ≤ T) (k : ℕ) (hk : 0 < k)
    (h : exp 1 ^ 2 * T ≤ k) :
    T^k / (k.factorial : ℝ) ≤ exp (-(k : ℝ)) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have root : 1 ≤ √(2 * π * k) := by
    apply le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have fac : ((k:ℝ) / exp 1)^k ≤ k.factorial :=
    (le_mul_of_one_le_left (by positivity) root).trans (Stirling.le_factorial_stirling k)
  have ratio : exp 1 * T / k ≤ exp (-1) := by
    rw [exp_neg, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ T^k / ((k:ℝ) / exp 1)^k := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) fac
    _ = (exp 1 * T / k)^k := by rw [← div_pow, div_div_eq_mul_div, mul_comm T]
    _ ≤ exp (-1)^k := pow_le_pow_left₀ (by positivity) ratio k
    _ = _ := by rw [← exp_natCast_mul]; simp

/-- nt.additive.brun.proof, step 2. Bound every finite initial segment
of the omitted exponential series by a geometric series. -/
theorem tail (T : ℝ) (ht : 0 ≤ T) (r m : ℕ) (hr : exp 1 ^ 2 * T ≤ r) :
    (∑ i ∈ range m, T^(r+1+i) / ((r+1+i).factorial : ℝ)) ≤
      2 * exp (-(r:ℝ)) := by
  have aux (n : ℕ) :
      (∑ i ∈ range n, T^(r+1+i) / ((r+1+i).factorial : ℝ)) +
        exp (-((r:ℝ)+n)) ≤ exp (-(r:ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h := term T ht (r+1+n) (by omega)
        (hr.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))
      push_cast at h ⊢
      have e : 2 * exp (-((r:ℝ)+1+n)) ≤ exp (-((r:ℝ)+n)) := by
        calc
          _ ≤ exp 1 * exp (-((r:ℝ)+1+n)) :=
            mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos _).le
          _ = _ := by rw [← exp_add]; congr 1; ring
      rw [show (r:ℝ)+(n+1) = r+1+n by ring]
      linarith
  linarith [aux m, exp_pos (-((r:ℝ)+m)), exp_pos (-(r:ℝ))]

end Arche.Lessons.Additive.Brun
