import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-! The analytic part of nt.units.class-number-formula.proof: the limit for `s → 1` in step 3 and
the value at `s = 1` in step 4. -/

open Filter Topology MeasureTheory Set
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberSeries

/-! ### Step 3. The limit -/

/-- If the sums of `b(n)` are `O(√N)`, then `∑ b(n) n^(-s) = s ∫ B(t) t^(-s-1) dt` stays bounded
for `s → 1`. -/
lemma boundedSeries (b : ℕ → ℂ) (K : ℝ) (hK : ∀ N : ℕ, ‖∑ n ∈ Finset.Icc 1 N, b n‖ ≤ K*(√N+1))
    {s : ℝ} (hs : 1 < s) (sum : LSeriesSummable b s) : ‖LSeries b s‖ ≤ 4*K := by
  have K0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  have big (N : ℕ) (hN : 1 ≤ N) : ‖∑ n ∈ Finset.Icc 1 N, b n‖ ≤ 2*K*(N:ℝ)^(1/2:ℝ) := by
    have h := hK N
    rw [Real.sqrt_eq_rpow] at h
    have : (1:ℝ) ≤ (N:ℝ)^(1/2:ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    nlinarith
  have O : (fun N ↦ ∑ n ∈ Finset.Icc 1 N, b n) =O[atTop] fun N ↦ (N:ℝ)^(1/2:ℝ) := by
    refine Asymptotics.IsBigO.of_bound (2*K) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (by positivity)]
    exact big N hN
  rw [LSeries_eq_mul_integral b (r := 1/2) (by norm_num) (by rw [Complex.ofReal_re]; linarith) sum O,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have int : IntegrableOn (fun t : ℝ => 2*K*t^(-s-1/2)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have le := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 1))
    (f := fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n)*(t:ℂ)^(-((s:ℂ)+1))) int (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      have t1 : (1:ℝ) < t := ht
      have t0 : 0 < t := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos t0]
      have f := big ⌊t⌋₊ (Nat.le_floor (by simpa using t1.le))
      have g : ((⌊t⌋₊:ℕ):ℝ)^(1/2:ℝ) ≤ t^(1/2:ℝ) :=
        Real.rpow_le_rpow (by positivity) (Nat.floor_le t0.le) (by norm_num)
      have e : t^(-s-1/2) = t^(1/2:ℝ)*t^((-((s:ℂ)+1)).re) := by
        rw [← Real.rpow_add t0]; congr 1; simp; ring
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (f.trans (by gcongr)) (by positivity))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow] at le
  calc _ ≤ s*(2*K*(-1/(-s-1/2+1))) := by gcongr
    _ = 2*K*(s/(s-1/2)) := by
      rw [show -s-1/2+1 = -(s-1/2) by ring, neg_div_neg_eq]; ring
    _ ≤ 2*K*2 := by
      gcongr
      rw [div_le_iff₀ (by linarith)]; linarith
    _ = 4*K := by ring

/-- `(s-1) ∑ n^(-s) → 1`. -/
lemma zetaLimit : Tendsto (fun s : ℝ => ((s:ℂ)-1)*LSeries 1 s) (𝓝[>] 1) (𝓝 1) := by
  have h := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div (f := 1) (l := 1) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [this]) (fun s hs => LSeriesSummable_one_iff.mpr (by simpa using hs))
  exact h

/-- Let `a(n) = ∑_{d ∣ n} χ(d)` with bounded `χ` and `∑_{n ≤ N} a(n) = cN + O(√N)`. Then
`∑ χ(n) n^(-s) → c` for `s → 1`. -/
theorem limit (a χ : ℕ → ℂ) (c : ℂ) (K : ℝ) (hχ : ∀ n, ‖χ n‖ ≤ 1)
    (ha : ∀ n, n ≠ 0 → a n = ∑ d ∈ n.divisors, χ d)
    (hK : ∀ N : ℕ, ‖∑ n ∈ Finset.Icc 1 N, a n - c*N‖ ≤ K*(√N+1)) :
    Tendsto (fun s : ℝ => LSeries χ s) (𝓝[>] 1) (𝓝 c) := by
  have s1 (s : ℝ) (hs : 1 < s) : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_one_iff.mpr (by simpa using hs)
  have sχ (s : ℝ) (hs : 1 < s) : LSeriesSummable χ s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hχ n) (by simpa using hs)
  have conv (n : ℕ) (hn : n ≠ 0) : LSeries.convolution 1 χ n = a n := by
    rw [LSeries.convolution_def]
    beta_reduce
    rw [ha n hn, Nat.sum_divisorsAntidiagonal' (fun x y => (1:ℕ → ℂ) x * χ y)]
    simp
  -- the product of the two absolutely convergent series
  have prod (s : ℝ) (hs : 1 < s) : LSeries a s = LSeries 1 s * LSeries χ s := by
    rw [← LSeries_convolution' (s1 s hs) (sχ s hs)]
    exact LSeries_congr (fun {n} hn => (conv n hn).symm) _
  have sa (s : ℝ) (hs : 1 < s) : LSeriesSummable a s :=
    (LSeriesSummable_congr _ fun {n} hn => conv n hn).mp ((s1 s hs).convolution (sχ s hs))
  -- compare with `c ∑ n^(-s)`
  have bound (s : ℝ) (hs : 1 < s) : ‖LSeries 1 s * (LSeries χ s - c)‖ ≤ 4*K := by
    have sc : LSeriesSummable (c • (1 : ℕ → ℂ)) s := LSeriesSummable.smul c (s1 s hs)
    have := boundedSeries (a - c • (1 : ℕ → ℂ)) K (fun N => by
      have : ∑ n ∈ Finset.Icc 1 N, (a - c • (1 : ℕ → ℂ)) n = ∑ n ∈ Finset.Icc 1 N, a n - c*N := by
        simp [Finset.sum_sub_distrib, mul_comm]
      rw [this]; exact hK N) hs (LSeriesSummable.sub (sa s hs) sc)
    rw [LSeries_sub (sa s hs) sc, LSeries_smul, prod s hs] at this
    convert this using 2
    ring
  -- divide by `∑ n^(-s)`
  have z := zetaLimit
  have small : Tendsto (fun s : ℝ => ‖s-1‖*(4*K)/‖((s:ℂ)-1)*LSeries 1 s‖) (𝓝[>] 1) (𝓝 0) := by
    have t : Tendsto (fun s : ℝ => ‖s-1‖*(4*K)) (𝓝[>] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => ‖s-1‖*(4*K)) (𝓝 1) (𝓝 (‖(1:ℝ)-1‖*(4*K))) := by
        apply Continuous.tendsto; fun_prop
      simpa using this.mono_left nhdsWithin_le_nhds
    have q := t.div z.norm (by simp)
    rw [zero_div] at q
    exact q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
  have ne := z.eventually_ne (one_ne_zero)
  filter_upwards [ne, self_mem_nhdsWithin] with s hz hs
  have hs : 1 < s := hs
  rw [le_div_iff₀ (norm_pos_iff.mpr hz)]
  calc _ = ‖s-1‖ * ‖LSeries 1 s * (LSeries χ s - c)‖ := by
        rw [norm_mul, norm_mul, show ((s:ℂ)-1) = ((s-1 : ℝ):ℂ) by push_cast; rfl, Complex.norm_real]; ring
    _ ≤ _ := by gcongr; exact bound s hs

/-! ### Step 4. The value at `s = 1` -/

/-- Partial summation: if the sums of `x` are bounded by `M` and `u` decreases to a limit `≥ 0`,
then `|∑_{N ≤ i < N'} x_i u_i| ≤ 2 M u_N`. -/
lemma partialSummation (x u : ℕ → ℝ) (M : ℝ) (hM : ∀ n, |∑ i ∈ Finset.range n, x i| ≤ M)
    (anti : ∀ n, u (n+1) ≤ u n) (pos : ∀ n, 0 ≤ u n) (N k : ℕ) :
    |∑ i ∈ Finset.range (N+k), x i*u i - ∑ i ∈ Finset.range N, x i*u i| ≤ 2*M*u N := by
  let S := fun n => ∑ i ∈ Finset.range n, x i
  have d (n : ℕ) : |S n - S N| ≤ 2*M := by
    have := abs_sub (S n) (S N)
    linarith [hM n, hM N]
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- `∑ x_i u_i - (S_(N+k) - S_N) u_(N+k) = ∑ (S_(i+1) - S_N)(u_i - u_(i+1))`
  have ind : |∑ i ∈ Finset.range (N+k), x i*u i - ∑ i ∈ Finset.range N, x i*u i
      - (S (N+k) - S N)*u (N+k)| ≤ 2*M*(u N - u (N+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e : ∑ i ∈ Finset.range (N+(k+1)), x i*u i - ∑ i ∈ Finset.range N, x i*u i
          - (S (N+(k+1)) - S N)*u (N+(k+1))
          = (∑ i ∈ Finset.range (N+k), x i*u i - ∑ i ∈ Finset.range N, x i*u i
            - (S (N+k) - S N)*u (N+k)) + (S (N+k+1) - S N)*(u (N+k) - u (N+k+1)) := by
        rw [← add_assoc, Finset.sum_range_succ, show S (N+k+1) = S (N+k) + x (N+k) from
          Finset.sum_range_succ _ _]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (anti (N+k)))]
      have := mul_le_mul_of_nonneg_right (d (N+k+1)) (sub_nonneg.mpr (anti (N+k)))
      rw [← add_assoc]
      linarith
  have last : |(S (N+k) - S N)*u (N+k)| ≤ 2*M*u (N+k) := by
    rw [abs_mul, abs_of_nonneg (pos _)]
    exact mul_le_mul_of_nonneg_right (d _) (pos _)
  have := abs_add_le (∑ i ∈ Finset.range (N+k), x i*u i - ∑ i ∈ Finset.range N, x i*u i
      - (S (N+k) - S N)*u (N+k)) ((S (N+k) - S N)*u (N+k))
  rw [sub_add_cancel] at this
  linarith

/-- If the sums of `x(n)` are bounded, the series `∑ x(n) n^(-s)` converges uniformly for `s ≥ 1`,
so its limit for `s → 1` is the value at `s = 1`. -/
theorem valueAtOne (x : ℕ → ℝ) (M l : ℝ) (hM : ∀ n, |∑ i ∈ Finset.range n, x (i+1)| ≤ M)
    (sum : ∀ s : ℝ, 1 < s → Summable fun n : ℕ => x (n+1)/((n+1:ℕ):ℝ)^s)
    (lim : Tendsto (fun s : ℝ => ∑' n : ℕ, x (n+1)/((n+1:ℕ):ℝ)^s) (𝓝[>] 1) (𝓝 l)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)) atTop (𝓝 l) := by
  -- the tails are at most `2M/(N+1)`
  have tail (N : ℕ) (s : ℝ) (hs : 1 < s) : |∑' n : ℕ, x (n+1)/((n+1:ℕ):ℝ)^s
      - ∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)^s| ≤ 2*M/((N+1:ℕ):ℝ) := by
    have t := (sum s hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
    refine le_of_tendsto (t.sub_const _).abs (Eventually.of_forall fun k => ?_)
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have p := partialSummation (fun i => x (i+1)) (fun i => (((i+1:ℕ):ℝ)^s)⁻¹) M hM
      (fun n => by
        apply inv_anti₀ (by positivity)
        apply Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
      (fun n => by positivity) N k
    simp only [Function.comp, div_eq_mul_inv]
    rw [add_comm k N]
    refine p.trans ?_
    gcongr
    exact Real.self_le_rpow_of_one_le (by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) hs.le
  -- let `s → 1`
  have at1 (N : ℕ) : |l - ∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)| ≤ 2*M/((N+1:ℕ):ℝ) := by
    have c : Tendsto (fun s : ℝ => ∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)^s) (𝓝[>] 1)
        (𝓝 (∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ))) := by
      have : Tendsto (fun s : ℝ => ∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)^s) (𝓝 1)
          (𝓝 (∑ n ∈ Finset.range N, x (n+1)/((n+1:ℕ):ℝ)^(1:ℝ))) := by
        refine tendsto_finsetSum _ fun n _ => ?_
        refine tendsto_const_nhds.div ?_ (by positivity)
        exact (Real.continuous_const_rpow (by positivity)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (lim.sub c).abs ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using tail N s hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun N : ℕ => 2*M/((N+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2*M)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) z
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact at1 N
end Arche.Lessons.NumberFieldUnits.ClassNumberSeries
