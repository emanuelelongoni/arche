import Arche.Developments.PackOfCards.Basic

set_option autoImplicit false

open Real Filter Set MeasureTheory
open scoped Topology Nat

noncomputable section

namespace Arche.Developments.PackOfCards.Claim10

/-!
Certificate for the margin note on the bell in "Equally many heads" of
`dev.ana.series.stirling.pack-of-cards`. The column for `n + k` heads in `2n` throws has the width 1
and the height `C(2n, n + k) / 4^n`; the height in the middle is `p n`.
-/

/-- The quotient of the column at the distance `k` and the one in the middle. -/
def r (n k : ℕ) : ℝ := ((2 * n).choose (n + k) : ℝ) / ((2 * n).choose n : ℝ)

lemma middle_pos (n : ℕ) : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- One step away from the middle. -/
lemma r_succ {n k : ℕ} (h : k ≤ n) :
    r n (k + 1) = r n k * (((n : ℝ) - k) / (n + k + 1)) := by
  have e := Nat.choose_succ_right_eq (2 * n) (n + k)
  rw [show 2 * n - (n + k) = n - k by omega] at e
  have e' : ((2 * n).choose (n + k + 1) : ℝ) * (n + k + 1) =
      (2 * n).choose (n + k) * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub h]; exact_mod_cast e
  have m := (middle_pos n).ne'
  have p : (n : ℝ) + k + 1 ≠ 0 := by positivity
  rw [r, r, ← add_assoc]
  field_simp
  linarith

/-- The quotient lies between two values of the bell. -/
lemma r_bounds {n K : ℕ} (hK : K < n) {k : ℕ} (hk : k ≤ K) :
    exp (-((k : ℝ) ^ 2 / (n - K))) ≤ r n k ∧ r n k ≤ exp (-((k : ℝ) ^ 2 / (n + K))) := by
  have hK' : (K : ℝ) < n := by exact_mod_cast hK
  induction k with
  | zero => simp [r, (middle_pos n).ne']
  | succ k ih =>
    obtain ⟨l, u⟩ := ih (by omega)
    have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have a : 0 < (n : ℝ) - K := by linarith
    have b : 0 < (n : ℝ) + K := by linarith
    have c : 0 < (n : ℝ) - k := by linarith
    have d : 0 < (n : ℝ) + k + 1 := by linarith
    rw [r_succ (by omega)]
    push_cast
    constructor
    · -- `1/(1 + z) ≥ e^(-z)` for `z = (2k + 1)/(n - k)`
      have s : exp (-((2 * (k : ℝ) + 1) / (n - K))) ≤ ((n : ℝ) - k) / (n + k + 1) := by
        have h1 : (2 * (k : ℝ) + 1) / (n - k) ≤ (2 * (k : ℝ) + 1) / (n - K) :=
          div_le_div_of_nonneg_left (by positivity) a (by linarith)
        have h2 := add_one_le_exp ((2 * (k : ℝ) + 1) / (n - k))
        have h3 : (2 * (k : ℝ) + 1) / (n - k) + 1 = (n + k + 1) / (n - k) := by
          field_simp; ring
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div, ← h3]
        exact h2.trans (exp_le_exp.2 h1)
      calc exp (-(((k : ℝ) + 1) ^ 2 / (n - K)))
          = exp (-((k : ℝ) ^ 2 / (n - K))) * exp (-((2 * (k : ℝ) + 1) / (n - K))) := by
            rw [← exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul l s (exp_pos _).le ((exp_pos _).le.trans l)
    · -- `1 - z ≤ e^(-z)` for `z = (2k + 1)/(n + k + 1)`
      have s : ((n : ℝ) - k) / (n + k + 1) ≤ exp (-((2 * (k : ℝ) + 1) / (n + K))) := by
        have h1 : (2 * (k : ℝ) + 1) / (n + K) ≤ (2 * (k : ℝ) + 1) / (n + k + 1) :=
          div_le_div_of_nonneg_left (by positivity) d (by linarith)
        have h2 := add_one_le_exp (-((2 * (k : ℝ) + 1) / (n + k + 1)))
        have h3 : -((2 * (k : ℝ) + 1) / (n + k + 1)) + 1 = ((n : ℝ) - k) / (n + k + 1) := by
          field_simp; ring
        rw [← h3]
        exact h2.trans (exp_le_exp.2 (neg_le_neg h1))
      calc r n k * (((n : ℝ) - k) / (n + k + 1))
          ≤ exp (-((k : ℝ) ^ 2 / (n + K))) * exp (-((2 * (k : ℝ) + 1) / (n + K))) :=
            mul_le_mul u s (by positivity) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring

/-- The limit for distances `k n ≥ 0`. -/
lemma r_limit {k : ℕ → ℕ} {t : ℝ} (h : Tendsto (fun n => (k n : ℝ) / √n) atTop (𝓝 t)) :
    Tendsto (fun n => r n (k n)) atTop (𝓝 (exp (-t ^ 2))) ∧ ∀ᶠ n in atTop, k n < n := by
  have root : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
  have small : Tendsto (fun n => (k n : ℝ) / √n * (1 / √n)) atTop (𝓝 0) := by
    simpa using h.mul root
  have ev : ∀ᶠ n in atTop, k n < n := by
    filter_upwards [small.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1] with n hn h1
    have n0 : (0 : ℝ) < n := by exact_mod_cast h1
    rw [div_mul_div_comm, mul_one, mul_self_sqrt n0.le, div_lt_one n0] at hn
    exact_mod_cast hn
  refine ⟨?_, ev⟩
  have lower : Tendsto (fun n => exp (-(((k n : ℝ) / √n) ^ 2 / (1 - (k n : ℝ) / √n * (1 / √n)))))
      atTop (𝓝 (exp (-t ^ 2))) := by
    have := ((h.pow 2).div (small.const_sub 1) (by norm_num)).neg.rexp
    simpa using this
  have upper : Tendsto (fun n => exp (-(((k n : ℝ) / √n) ^ 2 / (1 + (k n : ℝ) / √n * (1 / √n)))))
      atTop (𝓝 (exp (-t ^ 2))) := by
    have := ((h.pow 2).div (small.const_add 1) (by norm_num)).neg.rexp
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  all_goals
    filter_upwards [ev, eventually_ge_atTop 1] with n hn h1
    have n0 : (0 : ℝ) < n := by exact_mod_cast h1
    have hn' : (k n : ℝ) < n := by exact_mod_cast hn
    have b := r_bounds hn le_rfl
    rw [div_mul_div_comm, mul_one, mul_self_sqrt n0.le, div_pow, sq_sqrt n0.le]
  · have a : (n : ℝ) - k n ≠ 0 := by linarith
    have e : (k n : ℝ) ^ 2 / n / (1 - k n / n) = (k n : ℝ) ^ 2 / (n - k n) := by
      field_simp
    rw [e]; exact b.1
  · have e : (k n : ℝ) ^ 2 / n / (1 + k n / n) = (k n : ℝ) ^ 2 / (n + k n) := by
      field_simp
    rw [e]; exact b.2

/-- The columns at `n + k` and at `n - k` are equally high. -/
lemma mirror {n : ℕ} {k : ℤ} (h : k.natAbs < n) :
    (((2 * n).choose (n + k).toNat : ℕ) : ℝ) / ((2 * n).choose n : ℝ) = r n k.natAbs := by
  rw [r]
  rcases Int.natAbs_eq k with e | e
  · rw [show (n + k).toNat = n + k.natAbs by omega]
  · rw [show (n + k).toNat = 2 * n - (n + k.natAbs) by omega, Nat.choose_symm (by omega)]

/-- The height in the middle. -/
lemma p_eq (n : ℕ) : p n = ((2 * n).choose n : ℝ) / 4 ^ n := by
  have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at this
  have f0 : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [p, ← this]
  push_cast
  field_simp

/-- The bell. For whole numbers `k n`, of any sign, whose quotient with `√n` goes to `t`, the height
at the distance `k n` from the middle, divided by the height in the middle, goes to `e^(-t²)`. -/
theorem certificate :
    -- the columns together have the area 1
    (∀ n : ℕ, ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) / 4 ^ n = 1) ∧
    -- the height at the distance `k n`, compared with the one in the middle
    (∀ (k : ℕ → ℤ) (t : ℝ), Tendsto (fun n : ℕ => (k n : ℝ) / √n) atTop (𝓝 t) →
      Tendsto (fun n : ℕ => (((2 * n).choose (n + k n).toNat : ℕ) : ℝ) / ((2 * n).choose n : ℝ))
        atTop (𝓝 (exp (-t ^ 2))) ∧
      -- the number `n + k n` of heads is not negative for large `n`
      (∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℤ) + k n) ∧
      -- so the height is close to `h e^(-x²/n)`: the quotient goes to 1
      Tendsto (fun n : ℕ => (((2 * n).choose (n + k n).toNat : ℕ) : ℝ) / 4 ^ n /
        (((2 * n).choose n : ℝ) / 4 ^ n * exp (-(k n : ℝ) ^ 2 / n))) atTop (𝓝 1)) ∧
    -- the bell has the area `√(πn)`
    (∀ n : ℕ, 1 ≤ n → ∫ x : ℝ, exp (-x ^ 2 / n) = √(π * n)) ∧
    -- and the height in the middle is about `1/√(πn)`
    Tendsto (fun n : ℕ => ((2 * n).choose n : ℝ) / 4 ^ n / (1 / √(π * n))) atTop (𝓝 1) := by
  refine ⟨fun n => ?_, fun k t h => ?_, fun n hn => ?_, ?_⟩
  · rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
    have := Nat.sum_range_choose (2 * n)
    rw [pow_mul] at this
    exact_mod_cast this
  · have h' : Tendsto (fun n : ℕ => ((k n).natAbs : ℝ) / √n) atTop (𝓝 |t|) := by
      refine h.abs.congr fun n => ?_
      rw [abs_div, abs_of_nonneg (sqrt_nonneg _), Nat.cast_natAbs, Int.cast_abs]
    obtain ⟨l, ev⟩ := r_limit h'
    rw [sq_abs] at l
    have l' : Tendsto (fun n : ℕ =>
        (((2 * n).choose (n + k n).toNat : ℕ) : ℝ) / ((2 * n).choose n : ℝ))
        atTop (𝓝 (exp (-t ^ 2))) := by
      refine l.congr' ?_
      filter_upwards [ev] with n hn
      exact (mirror hn).symm
    refine ⟨l', ?_, ?_⟩
    · filter_upwards [ev] with n hn
      omega
    · have q := l'.div (h.pow 2).neg.rexp (exp_pos _).ne'
      rw [div_self (exp_pos _).ne'] at q
      refine q.congr' ?_
      filter_upwards with n
      have m := (middle_pos n).ne'
      have e : -((k n : ℝ) / √n) ^ 2 = -(k n : ℝ) ^ 2 / n := by
        rw [div_pow, sq_sqrt n.cast_nonneg, neg_div]
      simp only [Pi.div_apply]
      rw [e]
      field_simp
  · have := integral_gaussian (1 / (n : ℝ))
    rw [div_div_eq_mul_div, div_one] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 1
    ring
  · have l := chance_pi.const_mul √π
    rw [mul_one_div_cancel (by positivity)] at l
    refine l.congr fun n => ?_
    rw [← p_eq, sqrt_mul pi_pos.le, div_div_eq_mul_div, div_one]
    ring

end Arche.Developments.PackOfCards.Claim10
