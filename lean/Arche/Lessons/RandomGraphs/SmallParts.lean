import Mathlib
import Arche.Lessons.RandomGraphs.Components
import Arche.Lessons.RandomGraphs.Logs

/-! Step 1 of `prob.graphs.connected.proof`: for `p = (ln n + c) / n` the expected number of the
components with `k` vertices, summed over `2 ≤ k ≤ n / 2`, tends to zero. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace Arche.Lessons.RandomGraphs.SmallParts
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Components
open Arche.Lessons.RandomGraphs.Logs

/-- `n.choose k ≤ (e n / k) ^ k`. -/
lemma choose_mul_pow_le (n k : ℕ) : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (exp 1 * n) ^ k := by
  have a := Nat.choose_le_pow_div (α := ℝ) k n
  have b := pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  calc (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (n : ℝ) ^ k / k.factorial * (k : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right a (by positivity)
    _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by ring
    _ ≤ (n : ℝ) ^ k * exp k := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by rw [mul_pow, ← exp_natCast_mul, mul_one, mul_comm]

/-- The bound for one `k`. -/
lemma bound_le {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1) :
    bound n p k ≤ 1 / p * (exp 1 * (n * p) * exp (-(p * (n - k)))) ^ k := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have a : (k : ℝ) ^ (k - 2) ≤ (k : ℝ) ^ k := pow_le_pow_right₀ k1 (Nat.sub_le _ _)
  have b : (1 - p) ^ (k * (n - k)) ≤ exp (-(p * (n - k))) ^ k := by
    rw [mul_comm k, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (by linarith) _) ?_ _
    have := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) (n - k)
    rwa [← exp_natCast_mul, Nat.cast_sub hn, show ((n : ℝ) - k) * -p = -(p * (n - k)) by ring] at this
  have c : p ^ (k - 1) = 1 / p * p ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  calc bound n p k ≤ n.choose k * (k : ℝ) ^ k * p ^ (k - 1) * exp (-(p * (n - k))) ^ k := by
        unfold bound
        have : 0 ≤ (1 - p) ^ (k * (n - k)) := pow_nonneg (by linarith) _
        gcongr
    _ ≤ (exp 1 * n) ^ k * p ^ (k - 1) * exp (-(p * (n - k))) ^ k := by
        gcongr
        exact choose_mul_pow_le n k
    _ = _ := by rw [c]; ring

/-- What holds for all large `n`. -/
lemma large (c : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < critical c n ∧ critical c n < 1 / 2 ∧ 1 ≤ n ∧
    1 ≤ log n + c ∧ log n + c ≤ 2 * log n ∧ log n + c ≤ √n ∧ (25:ℝ) ≤ n := by
  have a : ∀ᶠ n : ℕ in atTop, |log n ^ 1 / √n| < 1 / 2 :=
    (log_pow_div_sqrt 1).abs.eventually_lt_const (by norm_num)
  have s : Tendsto (fun n : ℕ => √n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [critical_pos c, critical_half c, eventually_ge_atTop 25,
    log_atTop.eventually_ge_atTop (1 - c), log_atTop.eventually_ge_atTop c, a,
    s.eventually_ge_atTop (2 * c)] with n h1 h2 h3 h4 h5 h6 h7
  have n0 : (0:ℝ) < √n := sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  refine ⟨h1, h2, by omega, by linarith, by linarith, ?_, by exact_mod_cast h3⟩
  rw [pow_one] at h6
  have := (abs_lt.mp h6).2
  rw [div_lt_iff₀ n0] at this
  linarith

/-- The two cases of the text: the bound is at most `n (D ln n / n) ^ k` for `k ≤ √n`, and at most
`n (D' ln n / √n) ^ k` for `√n < k ≤ n / 2`. -/
lemma cases (c : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc 2 (n / 2),
    ((k : ℝ) ≤ √n → bound n (critical c n) k ≤ n * (2 * exp 1 * exp (1 - c) * log n / n) ^ k) ∧
    (√n < k → bound n (critical c n) k ≤ n * (2 * exp 1 * exp (-c / 2) * log n / √n) ^ k) := by
  filter_upwards [large c] with n ⟨h0, h1, hn, l1, l2, l3, _⟩ k hk
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < √n := sqrt_pos.mpr n0
  have np : (n : ℝ) * critical c n = log n + c := by unfold critical; field_simp
  obtain ⟨k2, kn⟩ := mem_Icc.mp hk
  have kn' : (k : ℝ) ≤ n / 2 := by
    rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : k * 2 ≤ n)
  have b := bound_le (p := critical c n) (by omega : 1 ≤ k) (by omega : k ≤ n) h0 (by linarith)
  have first : 1 / critical c n ≤ n := by
    rw [div_le_iff₀ h0, np]; exact l1
  -- it is enough to bound the exponential
  have red : ∀ E : ℝ, exp (-(critical c n * (n - k))) ≤ E →
      bound n (critical c n) k ≤ n * (exp 1 * (2 * log n) * E) ^ k := by
    intro E hE
    refine b.trans ?_
    have : 0 ≤ log n := by linarith
    have : 0 ≤ E := (exp_pos _).le.trans hE
    have : 0 ≤ (n : ℝ) * critical c n := by positivity
    have : (n : ℝ) * critical c n ≤ 2 * log n := np.trans_le l2
    gcongr
  constructor
  · intro ks
    refine (red (exp (1 - c) / n) ?_).trans (le_of_eq (by congr 2; ring))
    -- `p k` is at most 1
    have pk : critical c n * k ≤ 1 := by
      have : critical c n * √n ≤ 1 := by
        unfold critical
        rw [div_mul_eq_mul_div, div_le_one n0]
        calc (log n + c) * √n ≤ √n * √n := mul_le_mul_of_nonneg_right l3 s0.le
          _ = n := mul_self_sqrt n0.le
      exact (mul_le_mul_of_nonneg_left ks h0.le).trans this
    rw [le_div_iff₀ n0]
    nth_rw 2 [← exp_log n0]
    rw [← exp_add, exp_le_exp]
    have : critical c n * (n - k) = log n + c - critical c n * k := by rw [← np]; ring
    linarith
  · intro _
    refine (red (exp (-c / 2) / √n) ?_).trans (le_of_eq (by congr 2; ring))
    rw [le_div_iff₀ s0, ← exp_log s0, ← exp_add, exp_le_exp, log_sqrt n0.le]
    have := mul_le_mul_of_nonneg_left kn' h0.le
    have : critical c n * (n - k) = log n + c - critical c n * k := by rw [← np]; ring
    have : critical c n * (n / 2) = (log n + c) / 2 := by rw [← np]; ring
    linarith

/-- Step 1: the sum of the bounds tends to zero. -/
lemma sum_bound (c : ℝ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Icc 2 (n / 2), bound n (critical c n) k) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * exp 1 * exp (1 - c) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = 2 * exp 1 * exp (-c / 2) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have D0' : 0 < D' := by rw [hD']; positivity
  have x1 : ∀ᶠ n : ℕ in atTop, D * log n / n < 1 / 2 := by
    have := (log_pow_div 1).const_mul D
    rw [mul_zero] at this
    filter_upwards [this.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)] with n h
    rwa [pow_one, ← mul_div_assoc] at h
  have y1 : ∀ᶠ n : ℕ in atTop, D' * log n / √n < 1 := by
    have := (log_pow_div_sqrt 1).const_mul D'
    rw [mul_zero] at this
    filter_upwards [this.eventually_lt_const one_pos] with n h
    rwa [pow_one, ← mul_div_assoc] at h
  -- the limit of the final bound
  have lim : Tendsto (fun n : ℕ => 2 * D ^ 2 * (log n ^ 2 / n) + D' ^ 5 * (log n ^ 5 / √n)) atTop
      (𝓝 0) := by
    simpa using ((log_pow_div 2).const_mul (2 * D ^ 2)).add
      ((log_pow_div_sqrt 5).const_mul (D' ^ 5))
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [large c] with n ⟨h0, h1, _⟩
    refine sum_nonneg fun k _ => ?_
    have : 0 ≤ (1 - critical c n) ^ (k * (n - k)) := pow_nonneg (by linarith) _
    unfold bound; positivity
  · filter_upwards [large c, cases c, x1, y1] with n ⟨h0, h1, hn, l1, l2, l3, n25⟩ hc hx hy
    rw [← hD, ← hD'] at hc
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have s0 : 0 < √n := sqrt_pos.mpr n0
    have l0 : 0 ≤ log n := by linarith
    have x0 : 0 ≤ D * log n / n := by positivity
    have y0 : 0 ≤ D' * log n / √n := by positivity
    have s5 : (5:ℝ) ≤ √n := by
      rw [le_sqrt (by norm_num) n0.le]; linarith
    -- each term is bounded by one of the two cases
    have term : ∀ k ∈ Icc 2 (n / 2), bound n (critical c n) k ≤
        n * (D * log n / n) ^ k + n * (D' * log n / √n) ^ 5 := by
      intro k hk
      rcases le_or_gt (k : ℝ) √n with h | h
      · exact ((hc k hk).1 h).trans (le_add_of_nonneg_right (by positivity))
      · refine ((hc k hk).2 h).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
        have : 5 ≤ k := by exact_mod_cast s5.trans h.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one y0 hy.le this) n0.le
    refine (sum_le_sum term).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    refine add_le_add ?_ ?_
    · have g : ∑ k ∈ Icc 2 (n / 2), (D * log n / n) ^ k ≤ 2 * (D * log n / n) ^ 2 := by
        have := geom_sum_Ico_le_of_lt_one (m := 2) (n := n / 2 + 1) x0 (by linarith)
        refine le_trans (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (this.trans ?_)
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg (D * log n / n)]
      refine (mul_le_mul_of_nonneg_left g n0.le).trans (le_of_eq ?_)
      field_simp
    · rw [sum_const, nsmul_eq_mul]
      have card : ((#(Icc 2 (n / 2)) : ℕ) : ℝ) ≤ n := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : n / 2 + 1 - 2 ≤ n)
      refine (mul_le_mul_of_nonneg_right card (by positivity)).trans (le_of_eq ?_)
      have s : √n ^ 2 = n := sq_sqrt n0.le
      have : (n : ℝ) * n = √n ^ 4 := by
        calc (n : ℝ) * n = √n ^ 2 * √n ^ 2 := by rw [s]
          _ = _ := by ring
      rw [← mul_assoc, this]
      field_simp

/-- Step 1: with high probability there is no component with `k` vertices, `2 ≤ k ≤ n / 2`. -/
lemma smallParts (c : ℝ) : Tendsto (fun n : ℕ => prob (critical c n)
    fun G : SimpleGraph (Fin n) => HasSmall G) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (sum_bound c)
  · filter_upwards [large c] with n ⟨h0, h1, _⟩
    exact prob_nonneg h0.le (by linarith) _
  · filter_upwards [large c] with n ⟨h0, h1, _⟩
    simpa using prob_hasSmall (V := Fin n) h0.le (by linarith : critical c n ≤ 1)

end Arche.Lessons.RandomGraphs.SmallParts
