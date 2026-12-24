import Mathlib
import Arche.Lessons.RandomGraphs.Logs

/-! Auxiliary for `Clique`, Step 1: the expected number `f n k` of sets of `k` joined vertices, the
number `k(n)` and its size, and `f (k(n) + 2) → 0`. -/

noncomputable section
open Filter
open scoped Topology
namespace Arche.Lessons.RandomGraphs.CliqueSizes
open Arche.Lessons.RandomGraphs.Logs

/-- `f(k) = (n choose k) 2 ^ (-(k choose 2))`. -/
def f (n k : ℕ) : ℝ := n.choose k * (1 / 2) ^ k.choose 2

/-- The largest `k ≤ n` with `f(k) ≥ ln n`. -/
def top (n : ℕ) : ℕ := Nat.findGreatest (fun k => Real.log n ≤ f n k) n

/-- `L = log₂ n`. -/
abbrev L (n : ℕ) : ℝ := Real.logb 2 n

lemma f_nonneg (n k : ℕ) : 0 ≤ f n k := by unfold f; positivity

lemma two_rpow_L {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ L n = n :=
  Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hn)

lemma L_atTop : Tendsto L atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

/-- For `n ≥ 1` there is such a `k`, so `k(n)` is defined by this condition. -/
lemma top_spec {n : ℕ} (hn : 1 ≤ n) : Real.log n ≤ f n (top n) :=
  Nat.findGreatest_spec (P := fun k => Real.log n ≤ f n k) hn (by
    simp only [f, Nat.choose_one_right]
    norm_num
    exact Real.log_le_self (Nat.cast_nonneg n))

lemma top_le (n : ℕ) : top n ≤ n := Nat.findGreatest_le n

lemma le_top {n k : ℕ} (hk : k ≤ n) (h : Real.log n ≤ f n k) : k ≤ top n :=
  Nat.le_findGreatest hk h

/-- A random set of `k` vertices contains `i` given vertices with a probability of at most
`(k / n) ^ i`. -/
lemma given {n k : ℕ} (hk : k ≤ n) : ∀ i ≤ k,
    (n - i).choose (k - i) * n ^ i ≤ k ^ i * n.choose k := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    obtain ⟨a, ha⟩ : ∃ a, n - i = a + 1 := ⟨n - i - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, k - i = b + 1 := ⟨k - i - 1, by omega⟩
    rw [ha, hb] at h
    rw [show n - (i + 1) = a by omega, show k - (i + 1) = b by omega]
    have c := Nat.add_one_mul_choose_eq a b
    have d : n * (b + 1) ≤ k * (a + 1) := by
      have : n * i ≥ k * i := Nat.mul_le_mul_right i hk
      rw [← ha, ← hb, Nat.mul_sub, Nat.mul_sub, mul_comm n k]
      omega
    have one : a.choose b * n ≤ k * (a + 1).choose (b + 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < a + 1 by omega)
      calc (a + 1) * (a.choose b * n) = (a + 1).choose (b + 1) * (n * (b + 1)) := by
            rw [← mul_assoc, c]; ring
        _ ≤ (a + 1).choose (b + 1) * (k * (a + 1)) := Nat.mul_le_mul_left _ d
        _ = _ := by ring
    calc a.choose b * n ^ (i + 1) = a.choose b * n * n ^ i := by ring
      _ ≤ k * (a + 1).choose (b + 1) * n ^ i := Nat.mul_le_mul_right _ one
      _ = k * ((a + 1).choose (b + 1) * n ^ i) := by ring
      _ ≤ k * (k ^ i * n.choose k) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

/-- `(n / k) ^ k ≤ n choose k`. -/
lemma pow_le (n k : ℕ) (hk : k ≤ n) : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * n.choose k := by
  have h := given hk k le_rfl
  rw [Nat.sub_self, Nat.choose_zero_right, one_mul] at h
  exact_mod_cast h

lemma half_pow (k : ℕ) : ((1 : ℝ) / 2) ^ k.choose 2 = 2 ^ (-(k * (k - 1) / 2) : ℝ) := by
  rw [← Nat.cast_choose_two ℝ k, Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]

/-- The upper bound for `f(k)`. -/
lemma f_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : f n k ≤ 2 ^ (k * (L n - (k - 1) / 2) : ℝ) := by
  have : (n.choose k : ℝ) ≤ 2 ^ (L n * k : ℝ) := by
    rw [Real.rpow_mul two_pos.le, two_rpow_L hn, Real.rpow_natCast]
    exact_mod_cast Nat.choose_le_pow n k
  rw [f, half_pow]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
  rw [← Real.rpow_add two_pos]
  congr 1; ring

/-- The lower bound for `f(k)`. -/
lemma le_f {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    2 ^ (k * (L n - Real.logb 2 k - (k - 1) / 2) : ℝ) ≤ f n k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have a : (2 : ℝ) ^ (L n * k : ℝ) = (n : ℝ) ^ k := by
    rw [Real.rpow_mul two_pos.le, two_rpow_L (hk.trans hn), Real.rpow_natCast]
  have b : (2 : ℝ) ^ (Real.logb 2 k * k : ℝ) = (k : ℝ) ^ k := by
    rw [Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) k0, Real.rpow_natCast]
  have c : (n : ℝ) ^ k / (k : ℝ) ^ k ≤ n.choose k := by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact pow_le n k hn
  rw [f, half_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c (by positivity))
  rw [← a, ← b, ← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
  congr 1; ring

/-- For large `n` the value `f(k)` is less than `ln n` for all `k ≥ (2 + ε) L`. -/
lemma upper {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (top n : ℝ) < (2 + ε) * L n := by
  filter_upwards [L_atTop.eventually_ge_atTop (1 / ε), L_atTop.eventually_gt_atTop 0,
    log_atTop.eventually_gt_atTop 1, eventually_ge_atTop 1] with n h h0 hl hn
  by_contra! g
  have h : 1 ≤ ε * L n := by rwa [div_le_iff₀' hε] at h
  have a := (top_spec hn).trans (f_le hn _)
  have : (2 : ℝ) ^ (top n * (L n - (top n - 1) / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
  linarith

/-- For large `n` the value `f(k)` is at least `n` for `k = ⌊(2 - ε) L⌋`. -/
lemma lower {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (2 - ε) * L n - 1 < top n := by
  have lim : Tendsto (fun n => Real.logb 2 (2 * L n) / L n) atTop (𝓝 0) := by
    have a : Tendsto (fun x : ℝ => Real.log x ^ 1 / x) atTop (𝓝 0) :=
      (Real.isLittleO_pow_log_id_atTop (n := 1)).tendsto_div_nhds_zero
    have b := (a.comp (L_atTop.const_mul_atTop two_pos)).const_mul (2 / Real.log 2)
    rw [mul_zero] at b
    refine b.congr' ?_
    filter_upwards [L_atTop.eventually_gt_atTop 0] with n h
    simp only [Function.comp_apply, pow_one, Real.logb]
    field_simp
  have small : Tendsto (fun n : ℕ => 2 * L n / n) atTop (𝓝 0) := by
    have := (log_pow_div 1).const_mul (2 / Real.log 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [L, Real.logb, pow_one]; ring
  filter_upwards [lim.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity),
    small.eventually_lt_const one_pos, L_atTop.eventually_ge_atTop (4 / ε + 1),
    eventually_ge_atTop 1] with n l s hL hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e4 : 4 ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
  have L0 : 0 < L n := by linarith
  set k := ⌊(2 - ε) * L n⌋₊ with hk
  have pos : 0 ≤ (2 - ε) * L n := mul_nonneg (by linarith) L0.le
  have k1 : (k : ℝ) ≤ (2 - ε) * L n := Nat.floor_le pos
  have k2 : (2 - ε) * L n < k + 1 := Nat.lt_floor_add_one _
  have big : 4 / ε ≤ k := by nlinarith
  have kpos : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have kn : k ≤ n := by
    rw [div_lt_one n0] at s
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have logk : Real.logb 2 k ≤ ε / 4 * L n := by
    rw [div_lt_iff₀ L0] at l
    refine (Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast kpos) ?_).trans l.le
    nlinarith
  have ex : L n ≤ k * (L n - Real.logb 2 k - (k - 1) / 2) := by
    have : ε / 4 * L n ≤ L n - Real.logb 2 k - (k - 1) / 2 := by nlinarith
    calc L n = 4 / ε * (ε / 4 * L n) := by field_simp
      _ ≤ k * (L n - Real.logb 2 k - (k - 1) / 2) :=
        mul_le_mul big this (by positivity) (Nat.cast_nonneg k)
  have : k ≤ top n := le_top kn <| (Real.log_le_self n0.le).trans <|
    (two_rpow_L hn).symm.le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two ex).trans
      (le_f kpos kn))
  have : (k : ℝ) ≤ top n := by exact_mod_cast this
  linarith

/-- `k(n) = (2 + o(1)) L`. -/
lemma ratio : Tendsto (fun n => (top n : ℝ) / (2 * L n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have := (((upper hδ).and (lower hδ (min_le_right _ _))).and
    ((L_atTop.eventually_gt_atTop 0).and (L_atTop.eventually_gt_atTop (1 / min ε 1))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp this
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨a, b⟩, h0, h1⟩ := hN n hn.le
  have h1 : 1 < min ε 1 * L n := by rwa [div_lt_iff₀' hδ] at h1
  have le : min ε 1 * L n ≤ ε * L n := mul_le_mul_of_nonneg_right (min_le_left _ _) h0.le
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε < top n / (2 * L n) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]
    linarith

/-- The quotient `f(k + 1) / f(k)` is at most `n 2 ^ (-k)`. -/
lemma step (n k : ℕ) : f n (k + 1) ≤ n * (1 / 2) ^ k * f n k := by
  have c : (n.choose (k + 1) : ℝ) ≤ n * n.choose k := by
    have h := Nat.choose_succ_right_eq n k
    have : n.choose (k + 1) ≤ n * n.choose k := by
      calc n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ k.succ_pos
        _ = n.choose k * (n - k) := h
        _ ≤ n.choose k * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := mul_comm _ _
    exact_mod_cast this
  have e : (k + 1).choose 2 = k + k.choose 2 := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
  rw [f, f, e, pow_add]
  calc _ ≤ (n * n.choose k : ℝ) * ((1 / 2) ^ k * (1 / 2) ^ k.choose 2) := by gcongr
    _ = _ := by ring

/-- `f (k(n) + 1) < ln n`. -/
lemma next {n : ℕ} (hn : 2 ≤ n) : f n (top n + 1) < Real.log n := by
  rcases Nat.lt_or_ge n (top n + 1) with h | h
  · rw [f, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    exact Real.log_pos (by exact_mod_cast hn)
  · by_contra! g
    have := le_top h g
    omega

/-- For large `n` we have `2 ^ (-k(n)) ≤ 2 n ^ (-3/2)`. -/
lemma half_top : ∀ᶠ n : ℕ in atTop, ((1 : ℝ) / 2) ^ top n ≤ 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
  filter_upwards [lower (ε := 1 / 2) (by norm_num) (by norm_num), eventually_ge_atTop 1]
    with n h hn
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← two_rpow_L hn,
    ← Real.rpow_mul two_pos.le]
  nth_rw 2 [← Real.rpow_one 2]
  rw [← Real.rpow_add two_pos]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- `f (k(n) + 2) → 0`. -/
lemma two_steps : Tendsto (fun n => f n (top n + 2)) atTop (𝓝 0) := by
  have lim := log_pow_div_sqrt 1
  refine squeeze_zero' (.of_forall fun n => f_nonneg _ _) ?_ lim
  filter_upwards [half_top, eventually_ge_atTop 2] with n h hn
  have n0 : (0 : ℝ) < n := by positivity
  have e : (n : ℝ) * (n : ℝ) ^ (-(3 / 2) : ℝ) = 1 / √n := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg n0.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add n0]; norm_num
  calc f n (top n + 2) ≤ n * (1 / 2) ^ (top n + 1) * f n (top n + 1) := step n _
    _ ≤ n * (n : ℝ) ^ (-(3 / 2) : ℝ) * Real.log n := by
        refine mul_le_mul ?_ (next hn).le (f_nonneg _ _) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ n0.le
        rw [pow_succ]; linarith
    _ = Real.log n ^ 1 / √n := by rw [e, pow_one]; ring

end Arche.Lessons.RandomGraphs.CliqueSizes
