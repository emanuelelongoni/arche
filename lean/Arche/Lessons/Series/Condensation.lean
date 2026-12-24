import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Series.Condensation

def C (a : ℕ → ℝ) (k : ℕ) := (2:ℝ)^k * a (2^k)
def P (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a (i+1)

/-- ana.series.condensation.proof. The original series starts at one. -/
theorem condensation (a : ℕ → ℝ) (hp : ∀ i ≥ 1, 0 ≤ a i)
    (hd : ∀ i ≥ 1, ∀ j ≥ i, a j ≤ a i) :
    Summable (fun i => a (i+1)) ↔ Summable (C a) := by
  have upper (k : ℕ) : P a (2^k-1) ≤ ∑ j ∈ range k, C a j := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have h : 0 < (2:ℕ)^k := by positivity
      have block : ∑ i ∈ Ico (2^k-1) (2^(k+1)-1), a (i+1) ≤ C a k := by
        calc
          _ ≤ ∑ _i ∈ Ico (2^k-1) (2^(k+1)-1 : ℕ), a (2^k) := by
            apply sum_le_sum
            intro i hi
            exact hd _ h _ (by have := (mem_Ico.mp hi).1; omega)
          _ = _ := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Ico,
              show 2^(k+1)-1-(2^k-1) = (2:ℕ)^k by rw [pow_succ]; omega]
            simp [C]
      unfold P at *
      rw [sum_range_succ, ← sum_range_add_sum_Ico (fun i => a (i+1))
        (show 2^k-1 ≤ (2:ℕ)^(k+1)-1 by rw [pow_succ]; omega)]
      exact add_le_add ih block
  have lower (k : ℕ) : ∑ j ∈ range (k+1), C a j ≤ 2 * P a (2^k) := by
    induction k with
    | zero => simp [C, P]; linarith [hp 1 le_rfl]
    | succ k ih =>
      have h : 0 < (2:ℕ)^k := by positivity
      have block : C a (k+1) ≤ 2 * ∑ i ∈ Ico (2^k) (2^(k+1)), a (i+1) := by
        calc
          _ = 2 * ∑ _i ∈ Ico (2^k) (2^(k+1) : ℕ), a (2^(k+1)) := by
            rw [sum_const, nsmul_eq_mul, Nat.card_Ico,
              show 2^(k+1)-2^k = (2:ℕ)^k by rw [pow_succ]; omega]
            simp only [C, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply sum_le_sum
            intro i hi
            exact hd _ (by omega) _ (mem_Ico.mp hi).2
      unfold P at *
      rw [sum_range_succ, ← sum_range_add_sum_Ico (fun i => a (i+1))
        (show 2^k ≤ (2:ℕ)^(k+1) by rw [pow_succ]; omega), mul_add]
      exact add_le_add ih block
  have pos (i : ℕ) := hp (i+1) (by omega)
  have cp (k : ℕ) : 0 ≤ C a k := mul_nonneg (by positivity) (hp _ (by exact Nat.one_le_pow _ _ (by decide)))
  constructor
  · intro hs
    apply summable_of_sum_range_le cp (c := 2 * ∑' i, a (i+1))
    intro n
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n)) (fun i _ _ => cp i)).trans
      ((lower n).trans (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => pos i)) (by norm_num)))
  · intro hs
    apply summable_of_sum_range_le pos (c := ∑' k, C a k)
    intro n
    have hn : n ≤ 2^n-1 := by have := Nat.lt_two_pow_self (n := n); omega
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => pos i)).trans
      ((upper n).trans (hs.sum_le_tsum _ (fun i _ => cp i)))

def power (s : ℝ) (n : ℕ) := 1 / (n:ℝ)^s

private lemma powers (s : ℝ) (hs : 0 < s) :
    Summable (fun i => power s (i+1)) ↔ 1 < s := by
  rw [condensation (power s) (by intros; unfold power; positivity) (by
    intro i hi j hij
    unfold power
    have : 0 < (i:ℝ) := by exact_mod_cast hi
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hij) hs.le))]
  have e : C (power s) = fun k : ℕ => ((2:ℝ)^(1-s))^k := by
    funext k
    simp only [C, power, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_one, div_pow]
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (k:ℝ), Real.rpow_mul_natCast (by norm_num)]
    ring
  rw [e, summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (by positivity),
    Real.rpow_lt_one_iff (by norm_num)]
  norm_num


def logTerm (p : ℕ) (n : ℕ) := 1 / ((n:ℝ) * (Real.logb 2 n)^p)

private lemma logs (p : ℕ) (hp : 0 < p) :
    Summable (fun i => logTerm p (i+2)) ↔ 1 < p := by
  let a := fun n => logTerm p (max n 2)
  have lp (i : ℕ) : 0 < Real.logb 2 (max i 2 : ℕ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < max i 2 by omega))
  have pos (i : ℕ) : 0 < ((max i 2 : ℕ):ℝ) := by exact_mod_cast (show 0 < max i 2 by omega)
  have hd : ∀ i ≥ 1, ∀ j ≥ i, a j ≤ a i := by
    intro i _ j hij
    have le : ((max i 2 : ℕ):ℝ) ≤ (max j 2 : ℕ) := by exact_mod_cast max_le_max hij (le_refl 2)
    exact one_div_le_one_div_of_le (mul_pos (pos i) (pow_pos (lp i) _))
      (mul_le_mul le (pow_le_pow_left₀ (lp i).le
        (Real.logb_le_logb_of_le (by norm_num) (pos i) le) _) (by exact pow_nonneg (lp i).le _) (pos j).le)
  have ac := condensation a (fun i _ => (one_div_pos.mpr (mul_pos (pos i) (pow_pos (lp i) _))).le) hd
  have eq : (fun i => logTerm p (i+2)) = fun i => a (i+2) := by
    funext i
    simp [a]
  rw [eq, summable_nat_add_iff, ← summable_nat_add_iff 1, ac, ← summable_nat_add_iff 1]
  have e : (fun i => C a (i+1)) = fun i => power (p:ℝ) (i+1) := by
    funext i
    have h : 2 ≤ (2:ℕ)^(i+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^i := by positivity
      omega
    simp only [C, a, max_eq_left h, logTerm, power, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one, Real.rpow_natCast]
    field_simp
  rw [e, powers _ (by exact_mod_cast hp)]
  norm_cast

-- Even with weak inequalities, a power cannot put every convergent positive
-- series eventually below it and every divergent one eventually above it.
def separates (s : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n ≥ 2, 0 < a n) →
    (Summable (fun i => a (i+2)) → ∀ᶠ n in atTop, a n ≤ power s n) ∧
    (¬ Summable (fun i => a (i+2)) → ∀ᶠ n in atTop, power s n ≤ a n)

private lemma noThreshold (s : ℝ) : ¬ separates s := by
  intro h
  rcases le_or_gt s 1 with hs | hs
  · have positive (n : ℕ) (hn : 2 ≤ n) : 0 < logTerm 1 n := by
      have hl := Real.logb_pos (by norm_num : (1:ℝ)<2)
        (show (1:ℝ) < n by exact_mod_cast hn)
      unfold logTerm
      positivity
    have div := (logs 1 (by decide)).not.mpr (by decide)
    obtain ⟨n,he,hn⟩ := (((h _ positive).2 div).and (eventually_ge_atTop 4)).exists
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ n by norm_num; exact_mod_cast hn)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hl
    have hp := Real.rpow_le_rpow_of_exponent_le hn'.le hs
    rw [Real.rpow_one] at hp
    apply he.not_gt
    unfold logTerm power
    rw [pow_one]
    exact one_div_lt_one_div_of_lt (by positivity)
      (hp.trans_lt (by norm_num at hl; nlinarith))
  · let t := (1+s)/2
    have ht : 1 < t := by unfold t; linarith
    have conv := (powers t (by linarith)).2 ht
    have conv' : Summable (fun i => power t (i+2)) := (summable_nat_add_iff 1).2 conv
    have positive (n : ℕ) (hn : 2 ≤ n) : 0 < power t n := by
      have : 0 < n := by omega
      unfold power
      positivity
    obtain ⟨n,he,hn⟩ := (((h _ positive).1 conv').and (eventually_ge_atTop 2)).exists
    have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
    exact he.not_gt (one_div_lt_one_div_of_lt (by positivity)
      (Real.rpow_lt_rpow_of_exponent_lt hn' (show t < s by unfold t; linarith)))

/-- ana.series.eg-powers. -/
theorem examples :
    (∀ s : ℝ, 0 < s → (Summable (fun i => power s (i+1)) ↔ 1 < s)) ∧
    Summable (fun i => power 1.01 (i+1)) ∧ ¬ Summable (fun i => power 1 (i+1)) ∧
    ¬ Summable (fun i => logTerm 1 (i+2)) ∧ Summable (fun i => logTerm 2 (i+2)) ∧
    (∀ s, ¬ separates s) := by
  refine ⟨powers, ?_⟩
  rw [powers _ (by norm_num), powers _ (by norm_num), logs _ (by decide), logs _ (by decide)]
  norm_num
  exact noThreshold

end Arche.Lessons.Series.Condensation
