import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.Trapezoids

open Real Filter Finset
open scoped Topology Nat

/-- The area between the curve of the logarithm and its chord over `[k, k+1]`. -/
def gap (k : ℕ) : ℝ := (∫ x in (k:ℝ)..(k+1:ℝ), log x) - (log k + log (k+1:ℝ)) / 2

/-- The sum of the areas over `[1, n]`. -/
def S (n : ℕ) : ℝ := ∑ k ∈ Ico 1 n, gap k

/-- The sequence whose limit is wanted. -/
def u (n : ℕ) : ℝ := n ! * exp n / ((n:ℝ) ^ n * √n)

lemma linearArea (a b p q : ℝ) :
    ∫ x in a..b, (p + q * x) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id]
  simp; ring

lemma logIntegrable {k : ℕ} : IntervalIntegrable log MeasureTheory.volume (k:ℝ) (k+1:ℝ) :=
  intervalIntegral.intervalIntegrable_log'

/-- Step 1, lower bound. The curve lies above the chord. -/
lemma aboveChord {k : ℕ} (hk : 0 < k) : 0 ≤ gap k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have key : ∫ x in (k:ℝ)..(k+1:ℝ), ((k+1) * log k - k * log (k+1:ℝ)
      + (log (k+1:ℝ) - log k) * x) ≤ ∫ x in (k:ℝ)..(k+1:ℝ), log x := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (by apply Continuous.intervalIntegrable; fun_prop) logIntegrable (fun x hx => ?_)
    have c := strictConcaveOn_log_Ioi.concaveOn.2 (show (k:ℝ) ∈ Set.Ioi 0 from hk')
      (show (k+1:ℝ) ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity)
      (show (0:ℝ) ≤ k+1-x by linarith [hx.2]) (show (0:ℝ) ≤ x-k by linarith [hx.1]) (by ring)
    simp only [smul_eq_mul] at c
    rw [show (k+1-x) * (k:ℝ) + (x-k) * (k+1) = x by ring] at c
    linarith
  rw [linearArea] at key
  unfold gap
  nlinarith

/-- Step 1, upper bound. The curve lies below the tangent at the middle of the interval. -/
lemma belowTangent {k : ℕ} (hk : 0 < k) : gap k ≤ 1 / (8 * k * (k+1)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set m : ℝ := k + 1/2 with hm
  have mp : 0 < m := by positivity
  have key : ∫ x in (k:ℝ)..(k+1:ℝ), log x ≤ ∫ x in (k:ℝ)..(k+1:ℝ), ((log m - 1) + m⁻¹ * x) := by
    refine intervalIntegral.integral_mono_on (by linarith) logIntegrable
      (by apply Continuous.intervalIntegrable; fun_prop) (fun x hx => ?_)
    have xp : 0 < x := hk'.trans_le hx.1
    have t := log_le_sub_one_of_pos (show 0 < m⁻¹ * x by positivity)
    rw [log_mul (by positivity) xp.ne', log_inv] at t
    linarith
  have area : ∫ x in (k:ℝ)..(k+1:ℝ), ((log m - 1) + m⁻¹ * x) = log m := by
    rw [linearArea, show ((k+1:ℝ)^2 - k^2)/2 = m by rw [hm]; ring, inv_mul_cancel₀ mp.ne']
    ring
  rw [area] at key
  have quotient : log m - (log k + log (k+1:ℝ)) / 2 = 1/2 * log (1 + 1 / (4 * k * (k+1))) := by
    have e : 1 + 1 / (4 * k * (k+1:ℝ)) = m ^ 2 / (k * (k+1)) := by
      rw [hm]; field_simp; ring
    rw [e, log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity)]
    push_cast; ring
  have l := log_le_sub_one_of_pos (show (0:ℝ) < 1 + 1 / (4 * k * (k+1)) by positivity)
  have e : 1 / (8 * k * (k+1:ℝ)) = 1/2 * (1 / (4 * k * (k+1))) := by field_simp; norm_num
  unfold gap
  rw [e]
  linarith

lemma telescope {k : ℕ} (hk : 0 < k) :
    1 / (8 * k * (k+1:ℝ)) = 1/8 * (1/k - 1/((k+1 : ℕ):ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  push_cast; field_simp; ring

lemma S_succ {n : ℕ} (hn : 1 ≤ n) : S (n+1) = S n + gap n := sum_Ico_succ_top hn _

lemma S_mono : Monotone S := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  · rw [S_succ hn]; linarith [aboveChord hn]

lemma S_tail {n N : ℕ} (hn : 1 ≤ n) (h : n ≤ N) : S N ≤ S n + 1/8 * (1/n - 1/N) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    have hN := hn.trans h
    have b := belowTangent hN
    rw [telescope hN] at b
    rw [S_succ hN]
    linarith

/-- Step 2, first part. The trapezoids give the factorial. -/
lemma logFactorial {n : ℕ} (hn : 1 ≤ n) :
    log n ! + n - n * log n - 1/2 * log n = 1 - S n := by
  induction n, hn using Nat.le_induction with
  | base => simp [S]
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have f : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
    rw [S_succ hn, gap, integral_log, Nat.factorial_succ]
    push_cast
    rw [log_mul (by positivity) f.ne']
    linarith

lemma u_pos {n : ℕ} (hn : 1 ≤ n) : 0 < u n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have f : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
  unfold u; positivity

lemma u_eq {n : ℕ} (hn : 1 ≤ n) : u n = exp (1 - S n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have f : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
  rw [← logFactorial hn, ← exp_log (u_pos hn)]
  congr 1
  rw [u, log_div (by positivity) (by positivity), log_mul f.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_sqrt hn'.le, log_exp]
  ring

/-- Step 2. The limit exists, is positive and bounds every member of the sequence. -/
lemma step2 : ∃ c : ℝ, 0 < c ∧ Tendsto u atTop (𝓝 c) ∧
    ∀ n : ℕ, 1 ≤ n → c ≤ u n ∧ u n ≤ c * exp (1 / (8 * n)) := by
  have bounded : BddAbove (Set.range S) := by
    refine ⟨1/8, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S]
    · have h := S_tail le_rfl hn
      have : (0:ℝ) ≤ 1/n := by positivity
      have z : S 1 = 0 := by simp [S]
      rw [z] at h
      push_cast at h
      linarith
  have lim := tendsto_atTop_ciSup S_mono bounded
  set E := ⨆ n, S n
  refine ⟨exp (1 - E), exp_pos _, ?_, fun n hn => ⟨?_, ?_⟩⟩
  · have h : Tendsto (fun n => exp (1 - S n)) atTop (𝓝 (exp (1 - E))) :=
      (continuous_exp.tendsto _).comp (lim.const_sub 1)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (u_eq hn).symm
  · rw [u_eq hn, exp_le_exp]
    linarith [le_ciSup bounded n]
  · rw [u_eq hn, ← exp_add, exp_le_exp]
    have : E ≤ S n + 1 / (8 * n) := by
      refine le_of_tendsto lim ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      have t := S_tail hn hN
      have p : (0:ℝ) ≤ 1/N := by positivity
      have e : 1 / (8 * (n:ℝ)) = 1/8 * (1/n) := by rw [one_div_mul_one_div]
      linarith
    linarith

/-- Step 3, the comparison with the product of Wallis. -/
lemma wallisForm {n : ℕ} (hn : 1 ≤ n) :
    Wallis.W n = (u n ^ 2 / u (2*n)) ^ 2 * (n / (2 * (2 * n + 1))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have f : (0:ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have f2 : (0:ℝ) < (2*n)! := by exact_mod_cast (2*n).factorial_pos
  have s1 : √(n:ℝ) ^ 2 = n := sq_sqrt hn'.le
  have s2 : √(2 * n:ℝ) ^ 2 = 2 * n := sq_sqrt (by positivity)
  have e2 : exp (2 * n : ℝ) = exp n ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have q : u n ^ 2 / u (2*n) = 4 ^ n * (n ! : ℝ) ^ 2 / (2*n)! * (√(2 * n) / √n ^ 2) := by
    unfold u
    push_cast
    rw [e2, mul_pow (2:ℝ), pow_mul (2:ℝ), show (2:ℝ)^2 = 4 by norm_num, pow_mul' (n:ℝ) 2 n]
    field_simp
  rw [Wallis.W_eq_factorial_ratio, q, mul_pow, div_pow (√(2 * n : ℝ)), s2, s1, pow_mul (2:ℝ)]
  norm_num
  rw [show (16:ℝ) ^ n = (4 ^ n) ^ 2 by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num]
  field_simp

/-- Step 3. The constant. -/
lemma step3 {c : ℝ} (hc : 0 < c) (h : Tendsto u atTop (𝓝 c)) : c = √(2 * π) := by
  have h2 : Tendsto (fun n => u (2*n)) atTop (𝓝 c) :=
    h.comp (tendsto_id.const_mul_atTop' two_pos)
  have q : Tendsto (fun n => u n ^ 2 / u (2*n)) atTop (𝓝 c) := by
    have := (h.pow 2).div h2 hc.ne'
    rwa [show c ^ 2 / c = c by field_simp] at this
  have r : Tendsto (fun n : ℕ => (n:ℝ) / (2 * (2 * n + 1))) atTop (𝓝 (1/4)) := by
    have a := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have b := (a.const_sub 1).div_const 4
    rw [sub_zero] at b
    refine b.congr (fun n => ?_)
    simp only [Function.comp, id]
    push_cast
    field_simp
    ring
  have w := (q.pow 2).mul r
  have w' : Tendsto Wallis.W atTop (𝓝 (c ^ 2 * (1/4))) := by
    refine w.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (wallisForm hn).symm
  have e := tendsto_nhds_unique w' Wallis.tendsto_W_nhds_pi_div_two
  rw [← sqrt_sq hc.le]
  congr 1
  linarith

lemma split {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) = u n * (√n * (n / exp 1) ^ n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : exp (n:ℝ) = exp 1 ^ n := by rw [← exp_natCast_mul]; simp
  unfold u
  rw [e, div_pow]
  field_simp

/-- ana.series.stirling.proof-by-trapezoids. Stirling's formula, and the two bounds of Step 2 with
the value of the constant, for every `n ≥ 1`. -/
theorem stirling :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n)) atTop (𝓝 1) ∧
    ∀ n : ℕ, 1 ≤ n → √(2 * π * n) * (n / exp 1) ^ n ≤ n ! ∧
      (n ! : ℝ) ≤ √(2 * π * n) * (n / exp 1) ^ n * exp (1 / (8 * n)) := by
  obtain ⟨c, hc, lim, bound⟩ := step2
  have value := step3 hc lim
  have root (n : ℕ) : √(2 * π * n) * (n / exp 1) ^ n = c * (√n * (n / exp 1) ^ n) := by
    rw [value, sqrt_mul (by positivity)]; ring
  constructor
  · have h := lim.div_const c
    rw [div_self hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [root, split hn, mul_div_mul_right _ _ (by positivity)]
  · intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have p : 0 < √(n:ℝ) * (n / exp 1) ^ n := by positivity
    obtain ⟨lower, upper⟩ := bound n hn
    rw [root, split hn]
    exact ⟨mul_le_mul_of_nonneg_right lower p.le,
      (mul_le_mul_of_nonneg_right upper p.le).trans_eq (by ring)⟩

end Arche.Lessons.SecondProofs.Trapezoids
