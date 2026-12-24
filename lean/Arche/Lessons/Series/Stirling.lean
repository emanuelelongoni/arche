import Mathlib
import Arche.Lessons.Series.Wallis

noncomputable section
open Real Filter Finset
open scoped Topology
namespace Arche.Lessons.Series.Stirling

def u (n : ℕ) : ℝ := n.factorial * exp n / ((n:ℝ)^n * √n)
def d (n : ℕ) := log (u n)

lemma upos {n : ℕ} (hn : 0 < n) : 0 < u n := by
  have := Nat.factorial_pos n
  unfold u
  positivity

lemma expand {n : ℕ} (hn : 0 < n) :
    d n = log n.factorial + n - (n * log n + log n / 2) := by
  have := Nat.factorial_pos n
  unfold d u
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_sqrt (by positivity), log_exp]

lemma difference {n : ℕ} (hn : 0 < n) :
    d n - d (n+1) = ((n:ℝ)+1/2) * log ((n+1:ℝ)/n) - 1 := by
  have := Nat.factorial_pos n
  rw [expand hn, expand (Nat.succ_pos n), Nat.factorial_succ]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity)]
  ring

lemma series {n : ℕ} (hn : 0 < n) (t : ℝ) (ht : t = 1/(2*n+1:ℝ))
    (hp : 0 < t) (hl : t < 1) :
    HasSum (fun k : ℕ => (t^2)^(k+1) / (2*((k:ℝ)+1)+1)) (d n - d (n+1)) := by
  have ratio : (n+1:ℝ)/n = (1+t)/(1-t) := by
    have h : 0 < 1-t := by linarith
    field_simp
    rw [ht]
    field_simp
    ring
  have coeff : (n:ℝ)+1/2 = 1/(2*t) := by rw [ht]; field_simp
  have h := (hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hp])).mul_left (1/(2*t))
  let f := fun k : ℕ => (t^2)^k / (2*(k:ℝ)+1)
  have full : HasSum f (1/(2*t) * (log (1+t) - log (1-t))) := by
    convert h using 1
    funext k
    unfold f
    rw [pow_succ t (2*k), pow_mul]
    field_simp
  have tail : HasSum (fun k => f (k+1)) (d n - d (n+1)) := by
    rw [hasSum_nat_add_iff, difference hn, ratio, coeff,
      log_div (by positivity) (by linarith)]
    simpa [f] using full
  simpa [f] using tail

-- Step 1. Compare the tail with a geometric series, strictly at k = 1.
lemma bounds {n : ℕ} (hn : 0 < n) :
    0 < d n - d (n+1) ∧ d n - d (n+1) < 1/12 * (1/(n:ℝ) - 1/(n+1:ℝ)) := by
  let t := 1/(2*n+1:ℝ)
  have hp : 0 < t := by unfold t; positivity
  have hl : t < 1 := by unfold t; rw [div_lt_one (by positivity)]; simpa
  have hs := series hn t rfl hp hl
  constructor
  · exact hasSum_lt (i := 0) (fun k => by dsimp; positivity) (by dsimp; positivity)
      (hasSum_zero (α := ℝ) (β := ℕ)) hs
  have geo := ((hasSum_geometric_of_lt_one (sq_nonneg t)
    (show t^2 < 1 by nlinarith)).mul_right (t^2)).div_const 3
  have upper : HasSum (fun k : ℕ => (t^2)^(k+1)/3)
      (1/12 * (1/(n:ℝ) - 1/(n+1:ℝ))) := by
    simp only [pow_succ (t^2)]
    convert geo using 1
    have h : 0 < 1-t^2 := by nlinarith
    rw [inv_mul_eq_div]
    field_simp [h.ne']
    unfold t
    field_simp
    ring
  refine hasSum_lt (i := 1) (fun k => ?_) ?_ hs upper
  · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  · exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num)

-- Step 2. Shift to start at one, then use monotone convergence.
lemma convergence : ∃ c : ℝ, 0 < c ∧ Tendsto u atTop (𝓝 c) := by
  let D := fun n : ℕ => d (n+1)
  let E := fun n : ℕ => D n - 1/12 * (1/((n:ℝ)+1))
  have dec : Antitone D := antitone_nat_of_succ_le fun n =>
    le_of_lt (sub_pos.mp (bounds (Nat.succ_pos n)).1)
  have inc : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n
    have h := (bounds (Nat.succ_pos n)).2
    unfold E D
    push_cast at *
    linarith
  have lower : BddBelow (Set.range D) := by
    refine ⟨E 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (inc (Nat.zero_le n)).trans (sub_le_self _ (by positivity))
  refine ⟨exp (⨅ n, D n), exp_pos _, ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (tendsto_atTop_ciInf dec lower).rexp.congr'
    (Eventually.of_forall fun n => exp_log (upos (Nat.succ_pos n)))

-- Step 3. The common factorial factor in the quotient and the product.
def F (n : ℕ) : ℝ := 4^n * (n.factorial:ℝ)^2 / (2*n).factorial

lemma quotient {n : ℕ} (hn : 0 < n) :
    u n ^ 2 / u (2*n) = F n * √(2/(n:ℝ)) := by
  have hf := Nat.factorial_pos (2*n)
  have he : exp (2*(n:ℝ)) = exp n ^ 2 := by rw [two_mul, exp_add, sq]
  unfold u F
  rw [div_pow, mul_pow, mul_pow, sq_sqrt (by positivity)]
  push_cast
  rw [he, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
    pow_mul, mul_pow, mul_pow, ← pow_mul (n:ℝ) n 2, ← pow_mul (n:ℝ) 2 n,
    Nat.mul_comm n 2, show (2:ℝ)^2 = 4 by norm_num]
  field_simp
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

lemma product (n : ℕ) : Wallis.W n = F n ^ 2 / (2*n+1:ℝ) := by
  induction n with
  | zero => norm_num [Wallis.W, F]
  | succ n ih =>
    have step : F (n+1) = F n * ((2*n+2:ℝ)/(2*n+1)) := by
      unfold F
      rw [Nat.mul_succ, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
        Nat.factorial_succ n, pow_succ]
      push_cast
      have := Nat.factorial_pos (2*n)
      field_simp
      ring
    unfold Wallis.W at *
    rw [prod_range_succ, ih, step]
    push_cast
    rw [show 2*((n:ℝ)+1)-1 = 2*n+1 by ring]
    field_simp

lemma compareProduct {n : ℕ} (hn : 0 < n) :
    Wallis.W n = (u n ^ 2 / u (2*n))^2 * (n / (2*(2*n+1:ℝ))) := by
  rw [product, quotient hn, mul_pow, sq_sqrt (by positivity)]
  field_simp

lemma constant {c : ℝ} (hc : 0 < c) (hu : Tendsto u atTop (𝓝 c)) : c = √(2*π) := by
  have doubled : Tendsto (fun n : ℕ => u (2*n)) atTop (𝓝 c) :=
    hu.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => 2*n)
      (fun n => by omega) tendsto_id)
  have q : Tendsto (fun n => u n ^ 2 / u (2*n)) atTop (𝓝 c) := by
    simpa [sq, hc.ne'] using! (hu.pow 2).div doubled hc.ne'
  have r : Tendsto (fun n : ℕ => n / (2*(2*n+1:ℝ))) atTop (𝓝 (1/4:ℝ)) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2).const_mul 2
    have l := h.inv₀ (by norm_num)
    norm_num at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    field_simp
  have rhs : Tendsto Wallis.W atTop (𝓝 (c^2 * (1/4))) := by
    apply ((q.pow 2).mul r).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (compareProduct hn).symm
  have eq := tendsto_nhds_unique Wallis.wallis rhs
  rw [show 2*π = c^2 by linarith, Real.sqrt_sq hc.le]

/-- ana.series.stirling.proof. The factorial divided by √(2πn) (n/e)^n tends to one. -/
theorem stirling : Tendsto (fun n : ℕ =>
    (n.factorial:ℝ) / (√(2*π*n) * ((n:ℝ)/exp 1)^n)) atTop (𝓝 1) := by
  obtain ⟨c,hc,hu⟩ := convergence
  have h := hu.div_const c
  rw [div_self hc.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [constant hc hu, Real.sqrt_mul (by positivity : 0 ≤ 2*π), div_pow, ← Real.exp_natCast_mul, mul_one]
  unfold u
  field_simp

end Arche.Lessons.Series.Stirling