import Arche.Developments.DistancesAlone.Claim1

namespace Arche.Lessons.Astra.ClaimsDevAnaNearLimitsDistancesAlone1.Walk
open Arche.Developments.DistancesAlone
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits
open Filter Topology

variable {a b : ℤ} {x : ℕ → ℤ}

private lemma escape (y : ℕ → ℤ) (inc : ∀ n, y n < y (n+1)) (R : ℝ) :
    ∃ n, R < (y n : ℝ) := by
  have lower (n : ℕ) : y 0 + (n : ℤ) ≤ y n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := inc n
      omega
  obtain ⟨n, hn⟩ := exists_nat_gt (R - y 0)
  have h : (y 0 : ℝ) + n ≤ y n := by exact_mod_cast lower n
  exact ⟨n, by linarith⟩

/-- On taking two steps, the multiplier of differences is positive, so
the even terms form a strictly monotone sequence of integers. -/
lemma unbounded (step : ∀ n, x (n+1) = a + b * x n) (move : x 1 ≠ x 0)
    (hm : b ≠ -1) (hz : b ≠ 0) : ∀ R : ℝ, ∃ n, R < |(x n : ℝ)| := by
  let y (n : ℕ) := x (2*n)
  have recy (n : ℕ) : y (n+1) = a + b*a + b^2 * y n := by
    unfold y
    rw [show 2*(n+1) = 2*n+1+1 by omega, step (2*n+1), step (2*n)]
    ring
  have ne : y 1 ≠ y 0 := by
    have e : y 1 - y 0 = (1+b) * (x 1 - x 0) := by
      change x 2 - x 0 = _
      rw [step 1, step 0]
      ring
    exact sub_ne_zero.mp (e ▸ mul_ne_zero (show 1+b ≠ 0 by omega) (sub_ne_zero.mpr move))
  have lift (i j : ℕ) (h : y i < y j) : y (i+1) < y (j+1) := by
    rw [recy, recy]
    exact add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero hz)) _
  intro R
  rcases ne.lt_or_gt with h | h
  · have dec (n : ℕ) : y (n+1) < y n := by
      induction n with
      | zero => exact h
      | succ n ih => exact lift _ _ ih
    obtain ⟨n,hn⟩ := escape (fun i => -y i) (fun i => neg_lt_neg (dec i)) R
    rw [Int.cast_neg] at hn
    exact ⟨2*n, hn.trans_le (neg_le_abs _)⟩
  · have inc (n : ℕ) : y n < y (n+1) := by
      induction n with
      | zero => exact h
      | succ n ih => exact lift _ _ ih
    obtain ⟨n,hn⟩ := escape y inc R
    exact ⟨2*n, hn.trans_le (le_abs_self _)⟩

lemma period (step : ∀ n, x (n+1) = a + b * x n) (hm : b = -1) :
    ∀ n, x (n+2) = x n := by
  intro n
  rw [step (n+1), step n, hm]
  ring

lemma scales (a b u v : ℤ) :
    d (a + b*u) (a + b*v) = size b * d u v := by
  unfold d
  rw [show a+b*u-(a+b*v) = b*(u-v) by ring, Claim1.size_mul]

lemma oddCase (step : ∀ n, x (n+1) = a + b * x n) (odd : Odd b) :
    (∀ u v, d (a+b*u) (a+b*v) = d u v) ∧ (IsCauchy d x → x 1 = x 0) := by
  have one : size b = 1 := by
    have h : ¬ (2 : ℤ) ^ (0+1 : ℕ) ∣ b := by
      rw [pow_one]
      exact fun he => (Int.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr he)
    simpa using size_eq (k := 0) (by simp) h
  have iso (u v : ℤ) : d (a+b*u) (a+b*v) = d u v := by rw [scales,one,one_mul]
  refine ⟨iso,fun hc => ?_⟩
  have eq (n : ℕ) : d (x (n+1)) (x n) = d (x 1) (x 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc
        _ = d (a + b*x (n+1)) (a+b*x n) := congrArg₂ d (step _) (step _)
        _ = _ := (iso _ _).trans ih
  by_contra ne
  have pos := lt_of_le_of_ne (isDistance_d.nonneg (x 1) (x 0))
    (Ne.symm (mt (d_eq_zero _ _).mp ne))
  obtain ⟨n,hn⟩ := hc _ pos
  exact (hn (n+1) (Nat.le_succ _) n le_rfl).ne (eq n)

lemma tails (step : ∀ n, x (n+1) = a + b * x n) (even : Even b) (k m n : ℕ) :
    (2 : ℤ)^k ∣ x (m+k) - x (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,step,step,pow_succ',
      show a+b*x (m+k)-(a+b*x (n+k)) = b*(x (m+k)-x (n+k)) by ring]
    exact mul_dvd_mul (even_iff_two_dvd.mp even) ih

lemma cauchy (step : ∀ n, x (n+1) = a + b * x n) (even : Even b) : IsCauchy d x := by
  intro ε hε
  obtain ⟨k,hk⟩ := ((inv_pow_lim (b := 2) (by norm_num)).eventually_lt_const hε).exists
  refine ⟨k,fun m hm n hn => lt_of_le_of_lt ((size_le_iff (x m - x n) k).mpr ?_) hk⟩
  simpa [Nat.sub_add_cancel hm,Nat.sub_add_cancel hn] using tails step even k (m-k) (n-k)

lemma fixed (step : ∀ n, x (n+1) = a + b * x n) (even : Even b) (p : ℤ) :
    Lim d x p ↔ a = (1-b)*p := by
  rw [lim_d_iff]
  constructor
  · intro lim
    by_contra ne
    let z := a - (1-b)*p
    let k := padicValInt 2 z + 1
    obtain ⟨n,hn⟩ := lim k
    have hd := dvd_sub (hn (n+1) (Nat.le_succ _)) (dvd_mul_of_dvd_right (hn n le_rfl) b)
    rw [step n, show a + b*x n - p - b*(x n - p) = z by unfold z; ring] at hd
    exact (Nat.not_succ_le_self _) ((dvd_iff_le (sub_ne_zero.mpr ne) k).mp hd)
  · intro hp k
    have aux (n : ℕ) : (2 : ℤ)^n ∣ x n - p := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [step,pow_succ',show a+b*x n-p=b*(x n-p) by rw [hp]; ring]
        exact mul_dvd_mul (even_iff_two_dvd.mp even) ih
    exact ⟨k,fun n hn => dvd_trans (pow_dvd_pow _ hn) (aux n)⟩

theorem certificate (a b : ℤ) (x : ℕ → ℤ) (step : ∀ n, x (n+1) = a + b * x n) :
    (∀ n, x (n+2) - x (n+1) = b * (x (n+1) - x n)) ∧
    (Odd b → (∀ u v, d (a+b*u) (a+b*v) = d u v) ∧ (IsCauchy d x → x 1 = x 0)) ∧
    (Even b → b ≠ 0 →
      (∀ k : ℕ, (2 : ℤ)^k ∣ b → ¬ (2 : ℤ)^(k+1) ∣ b →
        ∀ u v, d (a+b*u) (a+b*v) = (2 : ℝ)^(-(k : ℤ)) * d u v) ∧
      IsCauchy d x ∧
      ((∃ p : ℤ, Lim d x p) ↔ (1-b) ∣ a ∨ x 1 = x 0) ∧
      ((1-b) ∣ a ∨ x 1 = x 0 → Lim d x (a / (1-b))) ∧
      ∀ p : ℤ, Lim d x p → p = a / (1-b)) ∧
    (x 1 ≠ x 0 → b ≠ -1 → b ≠ 0 → ∀ R : ℝ, ∃ n, R < |(x n : ℝ)|) ∧
    (b = -1 → ∀ n, x (n+2) = x n) := by
  refine ⟨?_,oddCase step,?_,unbounded step,period step⟩
  · intro n
    rw [step (n+1),step n]
    ring
  intro even _
  have nz : 1-b ≠ 0 := by obtain ⟨t,ht⟩ := even; omega
  have conv (h : (1-b) ∣ a ∨ x 1 = x 0) : Lim d x (a / (1-b)) := by
    have div : (1-b) ∣ a := h.elim id fun e => ⟨x 0,by rw [step 0] at e; nlinarith⟩
    exact (fixed step even _).mpr (Int.mul_ediv_cancel' div).symm
  refine ⟨?_,cauchy step even,⟨?_,fun h => ⟨_,conv h⟩⟩,conv,?_⟩
  · intro k hk hk' u v
    rw [scales,size_eq hk hk',zpow_neg,zpow_natCast]
  · rintro ⟨p,hp⟩
    exact Or.inl ⟨p,(fixed step even _).mp hp⟩
  · intro p hp
    rw [(fixed step even _).mp hp,Int.mul_ediv_cancel_left _ nz]

end Arche.Lessons.Astra.ClaimsDevAnaNearLimitsDistancesAlone1.Walk
