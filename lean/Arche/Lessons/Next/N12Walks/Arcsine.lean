import Arche.Lessons.Next.N12Walks.LastZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The arcsine law for the last tie

The chances `p n k = a_k a_{n-k}` of the last tie are compared with the numbers `g (k/n) / n`,
where `g` is the derivative of `G x = (2/π) arcsin √x`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Arcsine
open MeasureTheory Set Filter Topology
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Shared (a)

local notation "π" => Real.pi

/-- The chance that `2k` is the last time at `0`, of `2n` steps. -/
def p (n k : ℕ) : ℝ := a k * a (n - k)

/-- The density `1 / (π √(t(1-t)))`. -/
def g (t : ℝ) : ℝ := 1 / (π * √(t * (1 - t)))

/-- `(2/π) arcsin √x`. -/
def G (x : ℝ) : ℝ := 2 / π * Real.arcsin √x

lemma p_nonneg (n k : ℕ) : 0 ≤ p n k := mul_nonneg (AtHome.a_pos _).le (AtHome.a_pos _).le

lemma p_symm {n k : ℕ} (h : k ≤ n) : p n (n - k) = p n k := by
  rw [p, p, Nat.sub_sub_self h, mul_comm]

/-! ## The function `G` -/

lemma G_cont : Continuous G := by unfold G; fun_prop

/-- `G' = g` on `(0, 1)`. -/
lemma G_deriv {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : HasDerivAt G (g x) x := by
  have s1 : √x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa
  have s0 := Real.sqrt_pos.2 h0
  have k := ((Real.hasDerivAt_arcsin (by linarith) s1.ne).comp x
    (Real.hasDerivAt_sqrt h0.ne')).const_mul (2 / π)
  refine k.congr_deriv ?_
  have := Real.sqrt_pos.2 (sub_pos.2 h1)
  change _ = 1 / (π * √(x * (1 - x)))
  rw [Real.sq_sqrt h0.le, Real.sqrt_mul h0.le]
  field_simp

/-- `G (1 - x) = 1 - G x`. -/
lemma G_symm {x : ℝ} (h0 : 0 ≤ x) : G (1 - x) = 1 - G x := by
  have k := Real.arccos_eq_arcsin (Real.sqrt_nonneg x)
  rw [Real.sq_sqrt h0, Real.arccos] at k
  rw [G, G, ← k]
  field_simp

lemma g_cont : ContinuousOn g (Ioo 0 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have := Real.sqrt_pos.2 (mul_pos hx.1 (sub_pos.2 hx.2))
  have ne : π * √(x * (1 - x)) ≠ 0 := by positivity
  have c : ContinuousAt (fun t : ℝ => π * √(t * (1 - t))) x := by fun_prop
  exact ContinuousAt.div₀ continuousAt_const c ne

lemma g_nonneg (x : ℝ) : 0 ≤ g x := by unfold g; positivity

/-! ## Step 1: the middle part -/

/-- `1/(π √(k(n-k))) = g(k/n) / n`. -/
lemma g_div {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    g (k / n) / n = 1 / (π * √(k * (n - k : ℕ))) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (k : ℝ) * (n - k : ℕ) = (k / n * (1 - k / n)) * (n : ℝ) ^ 2 := by
    rw [Nat.cast_sub hk]; field_simp
  rw [e, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq n0.le, g, div_div, mul_assoc]

/-- The upper bound for `p`. -/
lemma p_le {n k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : p n k ≤ g (k / n) / n := by
  have x := AtHome.upper k h1
  have y := AtHome.upper (n - k) (by omega)
  rw [g_div (by omega) h2.le]
  refine (mul_le_mul x.le y.le (AtHome.a_pos _).le (by positivity)).trans_eq ?_
  rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity),
    show π * (k : ℝ) * (π * (n - k : ℕ)) = π ^ 2 * (k * (n - k : ℕ)) by ring,
    Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le]

/-- The lower bound for `p`. The quotient of the two bounds is `√(k(n-k) / ((k+1/2)(n-k+1/2)))`,
and this is at least `1 - n / (k(n-k))`. -/
lemma le_p {n k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) :
    g (k / n) / n * (1 - n / (k * (n - k : ℕ))) ≤ p n k := by
  have x := AtHome.lower k
  have y := AtHome.lower (n - k)
  rw [g_div (by omega) h2.le]
  refine le_trans ?_ (mul_le_mul x.le y.le (by positivity) (AtHome.a_pos _).le)
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have m1 : (1 : ℝ) ≤ (n - k : ℕ) := by exact_mod_cast (show 1 ≤ n - k by omega)
  have e : (n : ℝ) = k + (n - k : ℕ) := by rw [Nat.cast_sub h2.le]; ring
  rw [e]
  generalize ((n - k : ℕ) : ℝ) = m at *
  generalize (k : ℝ) = k at *
  rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity),
    show π * (k + 1 / 2) * (π * (m + 1 / 2)) = π ^ 2 * ((k + 1 / 2) * (m + 1 / 2)) by ring,
    Real.sqrt_mul (sq_nonneg π), Real.sqrt_sq Real.pi_pos.le]
  have A2 := Real.sq_sqrt (show 0 ≤ k * m by positivity)
  have B2 := Real.sq_sqrt (show 0 ≤ (k + 1 / 2) * (m + 1 / 2) by positivity)
  have A0 : 0 < √(k * m) := Real.sqrt_pos.2 (by positivity)
  have AB : √(k * m) ≤ √((k + 1 / 2) * (m + 1 / 2)) := Real.sqrt_le_sqrt (by nlinarith)
  generalize √(k * m) = A at *
  generalize √((k + 1 / 2) * (m + 1 / 2)) = B at *
  have B0 : 0 < B := A0.trans_le AB
  rw [← A2, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have q : (1 - (k + m) / A ^ 2) * B ≤ A := by
    rw [one_sub_div (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    -- `(A² - (k+m)) B ≤ A³`, since `A² B² - A⁴ = A² ((k+m)/2 + 1/4) ≤ (k+m) B²`
    have d : B ^ 2 - A ^ 2 ≤ k + m := by rw [A2, B2]; nlinarith
    have : (A ^ 2 - (k + m)) * B * B ≤ A * A ^ 2 * B := by
      nlinarith [mul_nonneg (sub_nonneg.2 AB) (by positivity : 0 ≤ A ^ 3), pow_pos B0 2,
        mul_nonneg (sub_nonneg.2 AB) (add_pos A0 B0).le, sq_nonneg (B ^ 2 - A ^ 2),
        mul_nonneg (sub_nonneg.2 d) (sq_nonneg B)]
    exact le_of_mul_le_mul_right this B0
  nlinarith [mul_le_mul_of_nonneg_left q Real.pi_pos.le]

variable {u v : ℝ}

/-- For `un < k ≤ vn` the number `p n k` is close to `g (k/n) / n`, uniformly in `k`. -/
lemma close_p (hu : 0 < u) (hv : v < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, u * n < k → k ≤ v * n → |p n k - g (k / n) / n| ≤ ε / n := by
  rcases lt_or_ge v u with vu | uv
  · filter_upwards with n k h1 h2
    have := mul_le_mul_of_nonneg_right vu.le (Nat.cast_nonneg (α := ℝ) n)
    linarith
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := u) (b := v)).bddAbove_image
    (g_cont.mono fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩)
  have M0 : 0 ≤ M := (g_nonneg u).trans (hM ⟨u, ⟨le_rfl, uv⟩, rfl⟩)
  have w : 0 < 1 - v := sub_pos.2 hv
  have small : Tendsto (fun n : ℕ => M / (u * (1 - v)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [small.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hs hn k h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < k := (mul_pos hu n0).trans h1
  have kn : (k : ℝ) < n := h2.trans_lt (by nlinarith)
  have k1 : 1 ≤ k := by exact_mod_cast k0
  have k2 : k < n := by exact_mod_cast kn
  have up := p_le k1 k2
  have lo := le_p k1 k2
  have gM : g (k / n) ≤ M := hM ⟨k / n, ⟨by rw [le_div_iff₀ n0]; exact h1.le,
    by rw [div_le_iff₀ n0]; exact h2⟩, rfl⟩
  have m0 : (1 - v) * n ≤ (n - k : ℕ) := by rw [Nat.cast_sub k2.le]; linarith
  have small' : (n : ℝ) / (k * (n - k : ℕ)) ≤ 1 / (u * (1 - v)) / n := by
    rw [div_div, div_le_div_iff₀ (mul_pos k0 (lt_of_lt_of_le (by positivity) m0)) (by positivity)]
    have := mul_le_mul h1.le m0 (by positivity) k0.le
    nlinarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 up)]
  calc g (k / n) / n - p n k ≤ g (k / n) / n * (n / (k * (n - k : ℕ))) := by linarith
    _ ≤ M / n * (1 / (u * (1 - v)) / n) := by gcongr
    _ = M / (u * (1 - v)) / n / n := by ring
    _ ≤ ε / n := by gcongr

/-- The sum of the numbers `g (k/n) / n` is a Riemann sum: each of them is close to the integral
`G (k/n) - G ((k-1)/n)` of `g`, uniformly in `k`, because `g` is uniformly continuous. -/
lemma close_g (hu : 0 < u) (hv : v < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, u * n < k → k ≤ v * n →
      |g (k / n) / n - (G (k / n) - G ((k - 1) / n))| ≤ ε / n := by
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous
    (g_cont.mono fun x (hx : x ∈ Icc (u / 2) v) => ⟨(half_pos hu).trans_le hx.1, hx.2.trans_lt hv⟩)
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuousOn_iff.1 uc ε hε
  have small : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [small.eventually (gt_mem_nhds hδ), small.eventually (gt_mem_nhds (half_pos hu)),
    eventually_ge_atTop 1] with n s1 s2 hn k h1 h2
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have x1 : u < k / n := by rwa [lt_div_iff₀ n0]
  have x2 : (k : ℝ) / n ≤ v := by rwa [div_le_iff₀ n0]
  have e : ((k : ℝ) - 1) / n = k / n - 1 / n := by ring
  have step : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨ξ, hξ, slope⟩ := exists_hasDerivAt_eq_slope G g
    (show ((k : ℝ) - 1) / n < k / n by rw [e]; linarith) G_cont.continuousOn fun x hx =>
      G_deriv (by linarith [hx.1]) (by linarith [hx.2])
  have dist : |g (k / n) - g ξ| ≤ ε := by
    refine (near (k / n) ⟨by linarith, x2⟩ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ?_).le
    rw [Real.dist_eq, abs_of_pos (by linarith [hξ.2])]
    linarith [hξ.1]
  have val : G (k / n) - G ((k - 1) / n) = g ξ / n := by
    rw [slope, e]; field_simp; ring
  rw [val, ← sub_div, abs_div, abs_of_pos n0]
  gcongr

/-- The sum of the `p n k` with `un < k ≤ vn`. -/
def mid (n : ℕ) (u v : ℝ) : ℝ := ∑ k ∈ Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊, p n k

lemma floor_lim {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n : ℕ => (⌊x * n⌋₊ : ℝ) / n) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

/-- Step 1. The sum of the `p n k` with `un < k ≤ vn` tends to `G v - G u`. -/
theorem middle (hu : 0 < u) (uv : u ≤ v) (hv : v < 1) :
    Tendsto (fun n => mid n u v) atTop (𝓝 (G v - G u)) := by
  have main : Tendsto (fun n : ℕ => G (⌊v * n⌋₊ / n) - G (⌊u * n⌋₊ / n)) atTop
      (𝓝 (G v - G u)) :=
    ((G_cont.tendsto v).comp (floor_lim (hu.le.trans uv))).sub
      ((G_cont.tendsto u).comp (floor_lim hu.le))
  have diff : Tendsto (fun n : ℕ => mid n u v - (G (⌊v * n⌋₊ / n) - G (⌊u * n⌋₊ / n))) atTop
      (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [close_p hu hv (show 0 < ε / 4 by positivity),
      close_g hu hv (show 0 < ε / 4 by positivity), eventually_ge_atTop 1] with n c1 c2 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have uvn : ⌊u * n⌋₊ ≤ ⌊v * n⌋₊ := Nat.floor_mono (by gcongr)
    have tel : ∑ k ∈ Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊, (G ((k : ℝ) / n) - G (((k : ℝ) - 1) / n)) =
        G (⌊v * n⌋₊ / n) - G (⌊u * n⌋₊ / n) := by
      generalize ⌊v * n⌋₊ = m at uvn
      induction m, uvn using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ioc_succ_top hm, ih]; push_cast; ring_nf
    rw [Real.dist_eq, sub_zero, ← tel, mid, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt
      (Finset.sum_le_card_nsmul _ _ (ε / 2 / n) fun k hk => ?_) ?_)
    · obtain ⟨k1, k2⟩ := Finset.mem_Ioc.1 hk
      have k1' : u * n < k := (Nat.floor_lt (by positivity)).1 k1
      have k2' : (k : ℝ) ≤ v * n :=
        (Nat.le_floor_iff (mul_nonneg (hu.le.trans uv) n0.le)).1 k2
      refine (abs_sub_le _ (g (k / n) / n) _).trans ((add_le_add (c1 k k1' k2') (c2 k k1' k2')).trans
        (le_of_eq (by ring)))
    · rw [nsmul_eq_mul, Nat.card_Ioc]
      have c : ((⌊v * n⌋₊ - ⌊u * n⌋₊ : ℕ) : ℝ) ≤ n := by
        have : ⌊v * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
        exact_mod_cast (Nat.sub_le _ _).trans this
      calc ((⌊v * n⌋₊ - ⌊u * n⌋₊ : ℕ) : ℝ) * (ε / 2 / n) ≤ n * (ε / 2 / n) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
  simpa using diff.add main

/-! ## Step 2: the ends, by symmetry -/

/-- The sum of the `p n k` with `k ≤ xn`. -/
def low (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), if (k : ℝ) ≤ x * n then p n k else 0

/-- The term with `k = yn`, if there is one. -/
def at' (n : ℕ) (y : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), if (k : ℝ) = y * n then p n k else 0

/-- A single term is at most `g(y)/n`, and tends to `0`. -/
lemma at_lim {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : Tendsto (fun n => at' n y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (g y))
    (.of_forall fun n => Finset.sum_nonneg fun k _ => by split <;> simp [p_nonneg]) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases c : ∃ k : ℕ, (k : ℝ) = y * n
  · obtain ⟨k, hk⟩ := c
    have k0 : (0 : ℝ) < k := by rw [hk]; positivity
    have kn : (k : ℝ) < n := by rw [hk]; nlinarith
    have k1 : 1 ≤ k := by exact_mod_cast k0
    have k2 : k < n := by exact_mod_cast kn
    rw [at', Finset.sum_eq_single k]
    · rw [ite_eq_left hk]
      refine (p_le k1 k2).trans_eq ?_
      rw [hk, mul_div_cancel_right₀ _ n0.ne']
    · intro j _ jk
      exact ite_eq_right fun e => jk (by exact_mod_cast e.trans hk.symm)
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [at', Finset.sum_eq_zero fun k _ => ite_eq_right fun e => c ⟨k, e⟩]
    exact div_nonneg (g_nonneg y) n0.le

/-- As `p n k = p n (n-k)`, the terms may be taken in the opposite order. -/
lemma reflect (n : ℕ) (Q : ℝ → Prop) [DecidablePred Q] :
    ∑ k ∈ Finset.range (n + 1), (if Q (n - k) then p n k else 0) =
      ∑ k ∈ Finset.range (n + 1), if Q k then p n k else 0 := by
  rw [← Finset.sum_range_reflect (fun k => if Q k then p n k else 0)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel, p_symm this, Nat.cast_sub this]

lemma mid_eq (n : ℕ) (hu : 0 ≤ u) (uv : u ≤ v) (hv : v ≤ 1) :
    mid n u v = ∑ k ∈ Finset.range (n + 1), if u * n < k ∧ k ≤ v * n then p n k else 0 := by
  have n0 : (0 : ℝ) ≤ n := by positivity
  rw [mid, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  rw [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range, Nat.floor_lt (by positivity),
    Nat.le_floor_iff (mul_nonneg (hu.trans uv) n0)]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have : (k : ℝ) ≤ n := h.2.trans (by nlinarith)
  exact Nat.lt_succ_iff.2 (by exact_mod_cast this)

/-- The two ends and the middle part. The term with `k = (1-x)n` is counted twice. -/
lemma ends (total : ∀ n, ∑ k ∈ Finset.range (n + 1), p n k = 1) (n : ℕ) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1 / 2) : 2 * low n x = 1 - mid n x (1 - x) + at' n (1 - x) := by
  have r := reflect n fun t => t ≤ x * n
  have : 2 * low n x + mid n x (1 - x) =
      ∑ k ∈ Finset.range (n + 1), p n k + at' n (1 - x) := by
    rw [two_mul]
    nth_rw 2 [low]
    rw [← r, mid_eq n h0 (by linarith) (by linarith), low, at',
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have n0 : (0 : ℝ) ≤ n := by positivity
    have half : x * n ≤ (1 - x) * n := by gcongr; linarith
    by_cases a : (k : ℝ) ≤ x * n
    · rw [ite_eq_left a, ite_eq_right (c := _ ∧ _) fun c => absurd c.1 (not_lt.2 a), add_zero]
      by_cases b : (k : ℝ) = (1 - x) * n
      · rw [ite_eq_left (show (n : ℝ) - k ≤ x * n by linarith), ite_eq_left b]
      · rw [ite_eq_right fun c : (n : ℝ) - k ≤ x * n => b (by linarith), ite_eq_right b]
    · have a' := not_le.1 a
      rw [ite_eq_right a, zero_add]
      rcases lt_trichotomy (k : ℝ) ((1 - x) * n) with b | b | b
      · rw [ite_eq_right (by linarith : ¬ (n : ℝ) - k ≤ x * n), ite_eq_left ⟨a', b.le⟩,
          ite_eq_right b.ne, zero_add, add_zero]
      · rw [ite_eq_left (by linarith : (n : ℝ) - k ≤ x * n), ite_eq_left ⟨a', b.le⟩, ite_eq_left b]
      · rw [ite_eq_left (by linarith : (n : ℝ) - k ≤ x * n),
          ite_eq_right (c := _ ∧ _) fun c => absurd c.2 (not_le.2 b), ite_eq_right b.ne']
  rw [total] at this
  linarith

theorem lower_half (total : ∀ n, ∑ k ∈ Finset.range (n + 1), p n k = 1) {x : ℝ} (h0 : 0 < x)
    (h1 : x ≤ 1 / 2) : Tendsto (fun n => low n x) atTop (𝓝 (G x)) := by
  have k := (((middle h0 (show x ≤ 1 - x by linarith) (by linarith)).const_sub 1).add
    (at_lim (show 0 < 1 - x by linarith) (by linarith))).div_const 2
  rw [G_symm h0.le, show (1 - (1 - G x - G x) + 0) / 2 = G x by ring] at k
  exact k.congr fun n => by rw [← ends total n h0.le h1]; ring

/-! ## Step 3: the other values -/

/-- The `k` with `k > xn` correspond to those with `n - k < (1-x)n`. -/
lemma upper_eq (total : ∀ n, ∑ k ∈ Finset.range (n + 1), p n k = 1) (n : ℕ) (x : ℝ) :
    low n x = 1 - low n (1 - x) + at' n (1 - x) := by
  have r := reflect n fun t => t < (1 - x) * n
  have s : low n (1 - x) = (∑ k ∈ Finset.range (n + 1),
      if (n : ℝ) - k < (1 - x) * n then p n k else 0) + at' n (1 - x) := by
    rw [r, low, at', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (k : ℝ) ((1 - x) * n) with b | b | b
    · simp [b, b.le, b.ne]
    · simp [b]
    · simp [not_le.2 b, not_lt.2 b.le, b.ne']
  rw [s, low]
  have : ∑ k ∈ Finset.range (n + 1), p n k = (∑ k ∈ Finset.range (n + 1),
      if (k : ℝ) ≤ x * n then p n k else 0) + ∑ k ∈ Finset.range (n + 1),
      if (n : ℝ) - k < (1 - x) * n then p n k else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases b : (k : ℝ) ≤ x * n
    · have : ¬ (n : ℝ) - k < (1 - x) * n := by linarith
      simp [b, this]
    · have : (n : ℝ) - k < (1 - x) * n := by linarith
      simp [b, this]
  rw [total] at this
  linarith

theorem limit (total : ∀ n, ∑ k ∈ Finset.range (n + 1), p n k = 1) {x : ℝ} (h0 : 0 ≤ x)
    (h1 : x ≤ 1) : Tendsto (fun n => low n x) atTop (𝓝 (G x)) := by
  rcases h0.eq_or_lt with rfl | h0
  · have e (n : ℕ) : low n 0 = a n := by
      rw [low, Finset.sum_eq_single 0]
      · simp [p]
      · intro k _ hk
        have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        exact ite_eq_right (by simpa using hk)
      · simp
    simpa [G, e] using AtHome.a_lim
  rcases h1.eq_or_lt with rfl | h1
  · have e (n : ℕ) : low n 1 = 1 := by
      refine Eq.trans ?_ (total n)
      refine Finset.sum_congr rfl fun k hk => ite_eq_left ?_
      rw [one_mul]; exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have : G 1 = 1 := by rw [G, Real.sqrt_one, Real.arcsin_one]; field_simp
    simp [this, e]
  rcases le_or_gt x (1 / 2) with h | h
  · exact lower_half total h0 h
  · have k := ((lower_half total (show 0 < 1 - x by linarith) (by linarith)).const_sub 1).add
      (at_lim (show 0 < 1 - x by linarith) (by linarith))
    rw [G_symm h0.le, sub_sub_cancel, add_zero] at k
    exact k.congr fun n => (upper_eq total n x).symm

/-! ## The walk -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-- `L_n`, the largest of the times `0, …, 2n` at which the walk with the tosses `X` is at `0`. -/
def L (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : ℕ :=
  sSup {t | t ≤ 2 * n ∧ Shared.pos (fun i => X i ω) t = 0}

omit [MeasurableSpace Ω] in
lemma L_greatest (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    IsGreatest {t | t ≤ 2 * n ∧ Shared.pos (fun i => X i ω) t = 0} (L X n ω) := by
  have bd : BddAbove {t | t ≤ 2 * n ∧ Shared.pos (fun i => X i ω) t = 0} :=
    ⟨2 * n, fun _ ht => ht.1⟩
  exact ⟨Nat.sSup_mem ⟨0, by simp⟩ bd, fun _ ht => le_csSup bd ht⟩

/-- The chance of `L_n ≤ 2nx` is the sum of the `p n k` with `k ≤ xn`. -/
lemma law (h : FairTosses μ X) (n : ℕ) (x : ℝ) :
    μ.real {ω | (L X n ω : ℝ) ≤ 2 * n * x} = low n x := by
  have e : {ω | (L X n ω : ℝ) ≤ 2 * n * x} =
      ⋃ k ∈ (Finset.range (n + 1)).filter fun k : ℕ => (k : ℝ) ≤ x * n,
        Shared.ev X (LastZero.last n (2 * k)) := by
    ext ω
    have gr := L_greatest X n ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    constructor
    · intro l
      obtain ⟨k, hk⟩ := Shared.even_of_home gr.1.2
      have := gr.1.1
      refine ⟨k, ⟨by omega, ?_⟩, ?_⟩
      · rw [hk] at l; push_cast at l; linarith
      · rw [← two_mul] at hk; rw [← hk]; exact gr
    · rintro ⟨k, ⟨_, hk⟩, l⟩
      rw [gr.unique l]; push_cast; linarith
  rw [e, measureReal_biUnion_finset, low, ← Finset.sum_filter]
  · exact Finset.sum_congr rfl fun k hk =>
      LastZero.last_chance h (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1))
  · intro i _ j _ ij
    refine disjoint_left.2 fun ω u v => ij ?_
    have : 2 * i = 2 * j := IsGreatest.unique u v
    omega
  · exact fun k _ => Shared.ev_meas h (LastZero.last_upto n (2 * k))

/-- `prob.walks.arcsine.proof`. The steps are given by independent fair tosses, on any probability
space, and `L X n` is the last time at `0` within `2n` steps. -/
theorem arcsine (h : FairTosses μ X) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Tendsto (fun n : ℕ => μ.real {ω | (L X n ω : ℝ) ≤ 2 * n * x}) atTop
      (𝓝 (2 / π * Real.arcsin √x)) := by
  simp_rw [law h]
  exact limit (LastZero.total h) h0 h1

end Arche.Lessons.Next.N12Walks.Arcsine
