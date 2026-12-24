import Mathlib
import Arche.Lessons.AnalyticPrimes.PrimeNumberTheorem
import Arche.Lessons.AnalyticPrimes.LogRatio

namespace Arche.Lessons.AnalyticPrimes.BlockSums
open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- The number of primes `p ≤ t`. -/
def count (t : ℝ) : ℝ := ⌊t⌋₊.primeCounting

lemma count_mono : Monotone count := fun _ _ h =>
  Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))

/-- The prime number theorem on the scale of `N`: about `d N / ln N` primes up to `d N`. -/
theorem scaled {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => count (d*x) * log x / x) atTop (𝓝 d) := by
  have h := PrimeNumberTheorem.primeNumberTheorem.1.comp (tendsto_id.const_mul_atTop hd)
  have logs := LogRatio.logRatio hd
  have q := (h.const_mul d).mul logs
  simp only [mul_one] at q
  refine q.congr' ?_
  filter_upwards [eventually_gt_atTop (1/d), eventually_gt_atTop 0] with x hx h0
  have h2 : 0 < log (d*x) := log_pos (by rwa [div_lt_iff₀' hd] at hx)
  simp only [Function.comp_apply, id, count]
  field_simp

/-- The count is close to `t / ln N`, uniformly for `t` from `N` to `2N`. -/
theorem near {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℝ in atTop, ∀ t ∈ Set.Icc N (2*N), |count t - t / log N| ≤ e * (N / log N) := by
  have h : ∀ᶠ x : ℝ in atTop, (⌊x⌋₊.primeCounting : ℝ) * log x / x ∈ Metric.closedBall 1 (e/4) :=
    PrimeNumberTheorem.primeNumberTheorem.1 (Metric.closedBall_mem_nhds 1 (by positivity))
  filter_upwards [eventually_forall_ge_atTop.mpr h, eventually_gt_atTop 1, tendsto_log_atTop.eventually_ge_atTop (4 * log 2 / e)]
    with N hN h1 hL t ht
  have h0 : 0 < N := by linarith
  have t0 : 0 < t := h0.trans_le ht.1
  have L0 : 0 < log N := log_pos h1
  have M0 : log N ≤ log t := log_le_log h0 ht.1
  have M1 : log t ≤ log 2 + log N := by
    rw [← log_mul two_ne_zero h0.ne']
    exact log_le_log t0 ht.2
  have T0 : 0 < log t := L0.trans_le M0
  have r := hN t ht.1
  rw [Metric.mem_closedBall, dist_eq] at r
  set r' := (⌊t⌋₊.primeCounting : ℝ) * log t / t - 1 with hr'
  have split : count t - t / log N =
      t / log t * r' - t / log t * ((log t - log N) / log N) := by
    rw [hr', count]
    field_simp
    ring
  have q : t / log t ≤ 2 * (N / log N) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by linarith) ht.2 L0 M0
  have g : |(log t - log N) / log N| ≤ e/4 := by
    rw [abs_of_nonneg (div_nonneg (by linarith) L0.le), div_le_iff₀ L0]
    rw [div_le_iff₀ he] at hL
    linarith
  have q0 : 0 < t / log t := by positivity
  rw [split]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos q0]
  have a := mul_le_mul q r (abs_nonneg _) (by positivity)
  have b := mul_le_mul q g (abs_nonneg _) (by positivity)
  linarith

/-- The sum of `p ^ (-s)` over the primes `N < p ≤ 2N`. -/
def block (N s : ℝ) : ℝ :=
  ∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, (n:ℝ)^(-s) * if n.Prime then 1 else 0

/-- The model of the block sum. -/
def model (N s : ℝ) : ℝ := ∫ t in N..2*N, t^(-s)

private lemma derivative {s t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t^(-s)) (-s * t^(-s-1)) t :=
  hasDerivAt_rpow_const (Or.inl ht.ne')

/-- Partial summation over one block. -/
theorem parts {N s : ℝ} (hN : 0 < N) :
    block N s = (2*N)^(-s) * count (2*N) - N^(-s) * count N -
      ∫ t in N..2*N, (-s * t^(-s-1)) * count t := by
  have C (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, if k.Prime then (1:ℝ) else 0) = count t := by
    rw [sum_boole, count, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_zero]
  have pos : ∀ t ∈ Set.Icc N (2*N), 0 < t := fun t ht => hN.trans_le ht.1
  have cont : ContinuousOn (fun t : ℝ => -s * t^(-s-1)) (Set.Icc N (2*N)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (pos t ht).ne')
  have h := sum_mul_eq_sub_sub_integral_mul (fun n => if n.Prime then (1:ℝ) else 0)
    (f := fun t : ℝ => t^(-s)) hN.le (by linarith : N ≤ 2*N)
    (fun t ht => (derivative (pos t ht)).differentiableAt)
    ((cont.congr fun t ht => (derivative (pos t ht)).deriv).integrableOn_Icc)
  simp only [C] at h
  rw [block, h, intervalIntegral.integral_of_le (by linarith)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [(derivative (hN.trans ht.1)).deriv]

/-- nt.analytic.false-density.witness, Dirichlet's sums: the sum over the primes of a block is
`(1/ln N) ∫ t^(-s) dt (1 + ε)`, with `ε → 0` uniformly for `1 < s ≤ 2`. -/
theorem uniform {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℝ in atTop, ∀ s : ℝ, 1 < s → s ≤ 2 →
      |block N s - model N s / log N| ≤ e * (model N s / log N) := by
  filter_upwards [near (by positivity : 0 < e/8), eventually_gt_atTop 1] with N h h1 s hs hs2
  have hN : 0 < N := by linarith
  have hle : N ≤ 2*N := by linarith
  have L0 : 0 < log N := log_pos h1
  have pos : ∀ t ∈ Set.uIcc N (2*N), 0 < t := fun t ht => by
    rw [Set.uIcc_of_le hle] at ht; exact hN.trans_le ht.1
  have cont (r : ℝ) : ContinuousOn (fun t : ℝ => t^r) (Set.uIcc N (2*N)) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (pos t ht).ne'
  have cont' : ContinuousOn (fun t : ℝ => -s * t^(-s-1)) (Set.uIcc N (2*N)) :=
    continuousOn_const.mul (cont _)
  have il : IntervalIntegrable (fun t => (-s * t^(-s-1)) * t) volume N (2*N) :=
    (cont'.mul continuousOn_id).intervalIntegrable
  -- integration by parts for the main term
  have main : (2*N)^(-s) * (2*N) - N^(-s) * N - ∫ t in N..2*N, (-s * t^(-s-1)) * t = model N s := by
    have i := intervalIntegral.integral_deriv_mul_eq_sub (a := N) (b := 2*N)
      (u := fun t : ℝ => t^(-s)) (v := fun t => t) (v' := fun _ => 1)
      (fun t ht => derivative (pos t ht)) (fun t _ => hasDerivAt_id' t)
      cont'.intervalIntegrable intervalIntegrable_const
    simp only [mul_one] at i
    rw [intervalIntegral.integral_add il (cont (-s)).intervalIntegrable] at i
    rw [← i, model]
    ring
  have ic : IntervalIntegrable (fun t => (-s * t^(-s-1)) * count t) volume N (2*N) :=
    count_mono.intervalIntegrable.continuousOn_mul cont'
  have rest : block N s - model N s / log N =
      (2*N)^(-s) * (count (2*N) - 2*N / log N) - N^(-s) * (count N - N / log N) -
      ∫ t in N..2*N, (-s * t^(-s-1)) * (count t - t / log N) := by
    have j : ∫ t in N..2*N, (-s * t^(-s-1)) * (count t - t / log N) =
        (∫ t in N..2*N, (-s * t^(-s-1)) * count t) -
        (∫ t in N..2*N, (-s * t^(-s-1)) * t) / log N := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub ic (il.div_const _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [j, parts hN, ← main]
    ring
  have total : ∫ t in N..2*N, s * t^(-s-1) = N^(-s) - (2*N)^(-s) := by
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => derivative (s := s) (pos t ht)) cont'.intervalIntegrable
    simp only [neg_mul, intervalIntegral.integral_neg] at i
    linarith
  set E := e/8 * (N / log N) with hE
  have E0 : 0 < E := by positivity
  have ie : IntervalIntegrable (fun t => s * t^(-s-1) * E) volume N (2*N) :=
    ((continuousOn_const.mul (cont _)).mul continuousOn_const).intervalIntegrable
  have tail : |∫ t in N..2*N, (-s * t^(-s-1)) * (count t - t / log N)| ≤
      (N^(-s) - (2*N)^(-s)) * E := by
    rw [← total, ← intervalIntegral.integral_mul_const, ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle (Eventually.of_forall fun t ht => ?_) ie
    have t0 : 0 < t := hN.trans ht.1
    rw [norm_mul, norm_eq_abs, norm_eq_abs, neg_mul, abs_neg,
      abs_of_pos (by positivity : 0 < s * t^(-s-1))]
    exact mul_le_mul_of_nonneg_left (h t ⟨ht.1.le, ht.2⟩) (by positivity)
  -- the model integral is not small
  have size : N * N^(-s) ≤ 4 * model N s := by
    have low : (2*N)^(-s) * N ≤ model N s := by
      have i := intervalIntegral.integral_mono_on hle
        (intervalIntegrable_const (μ := volume) (c := (2*N)^(-s))) (cont (-s)).intervalIntegrable
        (fun t ht => rpow_le_rpow_of_nonpos (hN.trans_le ht.1) ht.2 (by linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at i
      unfold model
      linarith
    have q : (1/4 : ℝ) ≤ 2^(-s) := by
      calc (1/4 : ℝ) = 2^(-2 : ℝ) := by rw [rpow_neg (by norm_num)]; norm_num
        _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [mul_rpow (by norm_num) hN.le] at low
    have : 1/4 * (N^(-s) * N) ≤ 2^(-s) * (N^(-s) * N) :=
      mul_le_mul_of_nonneg_right q (by positivity)
    linarith
  have a1 : |(2*N)^(-s) * (count (2*N) - 2*N / log N)| ≤ (2*N)^(-s) * E := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (h _ ⟨hle, le_rfl⟩) (by positivity)
  have a2 : |N^(-s) * (count N - N / log N)| ≤ N^(-s) * E := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (h _ ⟨le_rfl, hle⟩) (by positivity)
  rw [rest]
  calc _ ≤ (2*N)^(-s) * E + N^(-s) * E + (N^(-s) - (2*N)^(-s)) * E :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add a1 a2)) tail)
    _ = e/4 * (N * N^(-s)) / log N := by rw [hE]; ring
    _ ≤ e/4 * (4 * model N s) / log N := by gcongr
    _ = _ := by ring

end
end Arche.Lessons.AnalyticPrimes.BlockSums
