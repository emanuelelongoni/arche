import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
Certificates for the treatise "The primes", first part: the sum of the reciprocals, Chebyshev's
bounds, the prime number theorem, the line where the real part is one, and the four last digits.
The second part is `Primes2.lean` (the logarithmic integral, the Riemann hypothesis and Riemann's
formula), the third `Primes3.lean` (the counts), the fourth `Primes4.lean` (Riemann's formula for `x`
below `2`).
-/

namespace Arche.Developments.Treatises.Primes

open Finset Filter
open scoped Topology Nat.Prime Chebyshev ArithmeticFunction.vonMangoldt

/-! ### Euler's reason -/

/-- "`∏ 1/(1-1/p) = ∏ (1 + 1/p + 1/p² + ⋯) ≥ ∑ 1/n > log x`", the product over the primes `p ≤ x`
and the sum over the numbers `n ≤ x`, for every real `x ≥ 1`. -/
theorem euler {x : ℝ} (hx : 1 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (1 - 1 / (p : ℝ)) =
        ∏ p ∈ Nat.primesLE ⌊x⌋₊, ∑' k : ℕ, (1 / (p : ℝ)) ^ k ∧
      ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / (n : ℝ) ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (1 - 1 / (p : ℝ)) ∧
      Real.log x < ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / (n : ℝ) := by
  have small {p : ℕ} (hp : p.Prime) : 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) < 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact this⟩
  refine ⟨prod_congr rfl fun p hp => ?_, ?_, ?_⟩
  · have := small (Nat.prime_of_mem_primesLE hp)
    rw [tsum_geometric_of_lt_one this.1 this.2, one_div]
  · let f : ℕ →* ℝ :=
      { toFun := fun n => ((n : ℝ))⁻¹, map_one' := by simp, map_mul' := fun a b => by
          push_cast; rw [mul_inv] }
    have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f := f)
      (fun {p} hp => by
        have := small hp
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, norm_inv, Real.norm_natCast]
        rw [← one_div]; exact this.2) (⌊x⌋₊ + 1)
    have mem : ∀ n ∈ Icc 1 ⌊x⌋₊, n ∈ (⌊x⌋₊ + 1).smoothNumbers := fun n hn => by
      rw [mem_Icc] at hn; exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
    classical
    have s := h.2.summable.sum_le_tsum ((Icc 1 ⌊x⌋₊).subtype (· ∈ (⌊x⌋₊ + 1).smoothNumbers))
      fun _ _ => by simp [f]
    rw [h.2.tsum_eq, sum_subtype_of_mem (fun n => f n) mem] at s
    simpa [f, Nat.primesLE] using s
  · have h := log_add_one_le_harmonic ⌊x⌋₊
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have : Real.log x < Real.log (⌊x⌋₊ + 1) :=
      Real.log_lt_log (by linarith) (Nat.lt_floor_add_one x)
    simp only [one_div]
    exact this.trans_le h

lemma telescope (N : ℕ) : ∑ n ∈ Icc 2 (N + 1), 1 / ((n : ℝ) * (n - 1)) = 1 - 1 / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

/-- "Take logarithms, and `∑ 1/p` exceeds `log log x - 1`", for every real `x > 1`. -/
theorem reciprocals {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log x) - 1 < ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ) := by
  obtain ⟨-, a, b⟩ := euler hx.le
  have big {p : ℕ} (hp : p ∈ Nat.primesLE ⌊x⌋₊) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  have c := Real.log_lt_log (Real.log_pos hx) (b.trans_le a)
  have d : Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (1 - 1 / (p : ℝ))) ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 / (p : ℝ) + 1 / ((p : ℝ) * (p - 1))) := by
    have pos {p : ℕ} (hp : p ∈ Nat.primesLE ⌊x⌋₊) : 0 < 1 / (1 - 1 / (p : ℝ)) := by
      have := big hp
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      exact one_div_pos.mpr (by linarith)
    rw [Real.log_prod fun p hp => (pos hp).ne']
    refine sum_le_sum fun p hp => (Real.log_le_sub_one_of_pos (pos hp)).trans_eq ?_
    have := big hp
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (1 : ℝ) - 1 / p ≠ 0 := by
      have : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp
      rw [this]; positivity
    field_simp
    ring
  have e : ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / ((p : ℝ) * (p - 1)) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (t := Icc 2 (⌊x⌋₊ + 1)) (fun p hp => ?_)
      fun n hn _ => ?_).trans ((telescope _).trans_le ?_)
    · have := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨this.2.two_le, by omega⟩
    · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have : (0 : ℝ) ≤ n - 1 := by linarith
      positivity
    · have : (0 : ℝ) ≤ 1 / ((⌊x⌋₊ : ℝ) + 1) := by positivity
      linarith
  rw [sum_add_distrib] at d
  linarith

/-- "So this sum has no bound, while that of `1/n²` has one." -/
theorem more_than_squares :
    (∀ B : ℝ, ∃ x : ℝ, B < ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) ∧
      ∃ B : ℝ, ∀ N : ℕ, ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ B := by
  constructor
  · intro B
    have h := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (B + 1)).and (eventually_gt_atTop 1)
    obtain ⟨x, a, b⟩ := h.exists
    exact ⟨x, by have := reciprocals b; simp only [Function.comp] at a; linarith⟩
  · have h : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ⟨_, fun N => h.sum_le_tsum _ fun _ _ => by positivity⟩

/-! ### Chebyshev -/

/-- "The middle number of a row in Pascal's triangle is less than `4^n`", and "the product of the
primes between `n` and `2n` is less than `4^n`". -/
theorem middle {n : ℕ} (hn : 1 ≤ n) :
    (2 * n).choose n < 4 ^ n ∧ ∏ p ∈ Ioc n (2 * n) with p.Prime, p < 4 ^ n := by
  have a : (2 * n).choose n < 4 ^ n := Nat.centralBinom_lt_four_pow (by omega)
  refine ⟨a, (Nat.le_of_dvd (Nat.choose_pos (by omega)) ?_).trans_lt a⟩
  refine prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) fun p hp => ?_
  simp only [mem_filter, mem_Ioc] at hp
  exact hp.2.dvd_choose hp.1.1 (by omega) hp.1.2

/-- "If there are `k` of them, `n^k < 4^n`, so `k < log 4 · n / log n`", for `n ≥ 2`. Here `k` is
the number of the primes `p` with `n < p ≤ 2n`. -/
theorem upper {n : ℕ} (hn : 2 ≤ n) :
    n ^ #{p ∈ Ioc n (2 * n) | p.Prime} < 4 ^ n ∧
      (#{p ∈ Ioc n (2 * n) | p.Prime} : ℝ) < Real.log 4 * (n / Real.log n) := by
  have a : n ^ #{p ∈ Ioc n (2 * n) | p.Prime} < 4 ^ n := by
    refine lt_of_le_of_lt ?_ (middle (by omega : 1 ≤ n)).2
    rw [← prod_const]
    exact prod_le_prod fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  refine ⟨a, ?_⟩
  have l : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have b : ((n : ℝ)) ^ #{p ∈ Ioc n (2 * n) | p.Prime} < 4 ^ n := by exact_mod_cast a
  have c := Real.log_lt_log (by positivity) b
  rw [Real.log_pow, Real.log_pow] at c
  rw [← mul_div_assoc, lt_div_iff₀ l]
  linarith

/-- "The middle number is the largest in its row, so it is at least `4^n/(2n+1)`. And if a power of
a prime divides it, that power is at most `2n`. So it is at most `(2n)^π(2n)`." -/
theorem middle_lower {n : ℕ} (hn : 1 ≤ n) :
    (∀ r, (2 * n).choose r ≤ (2 * n).choose n) ∧
      (4 : ℝ) ^ n / (2 * n + 1) ≤ (2 * n).choose n ∧
      (∀ p k : ℕ, p.Prime → p ^ k ∣ (2 * n).choose n → p ^ k ≤ 2 * n) ∧
      (2 * n).choose n ≤ (2 * n) ^ π (2 * n) := by
  have pw (p k : ℕ) (hp : p.Prime) (h : p ^ k ∣ (2 * n).choose n) : p ^ k ≤ 2 * n :=
    (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization
      (Nat.choose_pos (by omega)).ne').mp h)).trans (Nat.pow_factorization_choose_le (by omega))
  refine ⟨fun r => Nat.choose_le_centralBinom r n, ?_, pw, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
    rw [mul_comm]
    exact_mod_cast this
  · have h := Nat.prod_pow_factorization_choose (2 * n) n (by omega)
    calc (2 * n).choose n
        = ∏ p ∈ range (2 * n + 1), p ^ ((2 * n).choose n).factorization p := h.symm
      _ = ∏ p ∈ Nat.primesLE (2 * n), p ^ ((2 * n).choose n).factorization p := by
        refine (prod_subset (fun p hp => ?_) fun p _ hp => ?_).symm
        · have := (Nat.mem_primesLE.mp hp).1
          exact mem_range.mpr (by omega)
        · by_cases q : p.Prime
          · exact absurd (Nat.mem_primesLE.mpr ⟨by have := mem_range.mp ‹_›; omega, q⟩) hp
          · rw [Nat.factorization_eq_zero_of_not_prime _ q, pow_zero]
      _ ≤ ∏ _p ∈ Nat.primesLE (2 * n), 2 * n :=
        prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = _ := by rw [prod_const, Nat.primesLE_card_eq_primeCounting]

/-- "There must be enough primes: `π(2n) ≥ (n log 4 - log(2n+1)) / log 2n`", for `n ≥ 1`. -/
theorem lower {n : ℕ} (_hn : 1 ≤ n) :
    (n * Real.log 4 - Real.log (2 * n + 1)) / Real.log (2 * n) ≤ (π (2 * n) : ℝ) := by
  have h := Chebyshev.pi_ge (2 * n)
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  push_cast at h
  rw [e]
  convert h using 3
  ring

/-- "`π(x) log x / x` tends to `1`": the prime number theorem. -/
theorem pnt : Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := Real.log_pos hx
    positivity)] at h
  refine h.congr fun x => ?_
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]

/-- "So `π(x)` stays between two multiples of `x / log x`", for all real `x ≥ 2`. -/
theorem chebyshev : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : ℝ, 2 ≤ x →
    a * (x / Real.log x) ≤ (π ⌊x⌋₊ : ℝ) ∧ (π ⌊x⌋₊ : ℝ) ≤ b * (x / Real.log x) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((pnt.eventually (Ioo_mem_nhds
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))).and (eventually_ge_atTop 2))
  have X2 : 2 ≤ X := (hX X le_rfl).2
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lX : 0 < Real.log X := Real.log_pos (by linarith)
  refine ⟨min (1 / 2) (Real.log 2 / X), max 2 (Real.log X), by positivity, by positivity,
    fun x hx => ?_⟩
  have x0 : 0 < x := by linarith
  have l : 0 < Real.log x := Real.log_pos (by linarith)
  have q : 0 < x / Real.log x := by positivity
  rcases le_total X x with h | h
  · obtain ⟨⟨a, b⟩, -⟩ := hX x h
    have e : (π ⌊x⌋₊ : ℝ) = (π ⌊x⌋₊ : ℝ) * Real.log x / x * (x / Real.log x) := by field_simp
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans a.le) q.le,
      mul_le_mul_of_nonneg_right (b.le.trans (le_max_left _ _)) q.le⟩
  · constructor
    · have one : (1 : ℝ) ≤ π ⌊x⌋₊ := by
        have : π 2 ≤ π ⌊x⌋₊ := Nat.monotone_primeCounting (Nat.le_floor (by exact_mod_cast hx))
        have two : π 2 = 1 := by decide
        exact_mod_cast two ▸ this
      refine le_trans ?_ one
      calc min (1 / 2) (Real.log 2 / X) * (x / Real.log x)
          ≤ Real.log 2 / X * (X / Real.log 2) := by
            gcongr
            exact min_le_right _ _
        _ = 1 := by field_simp
    · have c : (π ⌊x⌋₊ : ℝ) ≤ x := by
        have : π ⌊x⌋₊ ≤ ⌊x⌋₊ := by
          rw [← Nat.primesLE_card_eq_primeCounting]
          calc #(Nat.primesLE ⌊x⌋₊) ≤ #(Icc 1 ⌊x⌋₊) := card_le_card fun p hp => by
                have := Nat.mem_primesLE.mp hp
                exact mem_Icc.mpr ⟨this.2.pos, this.1⟩
            _ = _ := by simp
        exact (Nat.cast_le.mpr this).trans (Nat.floor_le x0.le)
      refine c.trans ?_
      have : Real.log x ≤ max 2 (Real.log X) :=
        (Real.log_le_log x0 h).trans (le_max_right _ _)
      rw [← mul_div_assoc, le_div_iff₀ l]
      nlinarith

/-! ### The line where the real part is one -/

/-- "`ζ(s) = ∑ 1/n^s = ∏ 1/(1-p^{-s})`. This holds where the real part of `s` is larger than `1`." -/
theorem euler_product {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => 1 / (n : ℂ) ^ s) (riemannZeta s) ∧
      HasProd (fun p : Nat.Primes => 1 / (1 - (p : ℂ) ^ (-s))) (riemannZeta s) := by
  refine ⟨?_, by simpa only [one_div] using riemannZeta_eulerProduct_hasProd hs⟩
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum

/-- "From there `ζ` is continued to the line where it is `1`. At `s = 1` it is infinite": the
function is differentiable at every `s ≠ 1`, and `(s-1) ζ(s)` tends to `1` at `s = 1`, so that the
absolute value of `ζ` tends to infinity there. The first trust note says that this continuation is
not proved in the text. -/
theorem continuation : (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) ∧
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) ∧
    Tendsto (fun s => ‖riemannZeta s‖) (𝓝[≠] 1) atTop := by
  refine ⟨fun s hs => differentiableAt_riemannZeta hs, riemannZeta_residue_one, ?_⟩
  have a : Tendsto (fun s : ℂ => ‖s - 1‖) (𝓝[≠] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ‖s - 1‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
        (continuous_id.sub continuous_const).norm.tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  have b := riemannZeta_residue_one.norm
  rw [norm_one] at b
  refine (b.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)
  simp only [Function.comp, norm_mul]
  field_simp

/-- "`3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0`", and what rests on it: "a zero of `ζ` on the line
above and below, at `s = 1 + it` with `t ≠ 0`. There is none." -/
theorem line : (∀ u : ℝ, 3 + 4 * Real.cos u + Real.cos (2 * u) = 2 * (1 + Real.cos u) ^ 2 ∧
      0 ≤ 2 * (1 + Real.cos u) ^ 2) ∧
    ∀ t : ℝ, t ≠ 0 → riemannZeta (1 + t * Complex.I) ≠ 0 := by
  refine ⟨fun u => ⟨by rw [Real.cos_two_mul]; ring, by positivity⟩, fun t _ => ?_⟩
  exact riemannZeta_ne_zero_of_one_le_re (by simp)

/-! ### The second staircase -/

/-- "At every power of a prime `p` let the staircase rise by `log p`: at `2` by `log 2`, at `3` by
`log 3`, at `4` again by `log 2`, at `6` not at all. Call its height `ψ(x)`." The rise at `n` is
Mathlib's `Λ n`, and `ψ x` is its sum over `n ≤ x`. -/
theorem staircase :
    (∀ x : ℝ, ψ x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n) ∧
      (∀ p k : ℕ, p.Prime → k ≠ 0 → Λ (p ^ k) = Real.log p) ∧
      (∀ n : ℕ, ¬ IsPrimePow n → Λ n = 0) ∧
      Λ 2 = Real.log 2 ∧ Λ 3 = Real.log 3 ∧ Λ 4 = Real.log 2 ∧ Λ 6 = 0 := by
  have a (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) : Λ (p ^ k) = Real.log p := by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have b (n : ℕ) (hn : ¬ IsPrimePow n) : Λ n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
  refine ⟨fun x => rfl, a, b, ?_, ?_, ?_, b 6 ?_⟩
  · simpa using a 2 1 Nat.prime_two one_ne_zero
  · simpa using a 3 1 Nat.prime_three one_ne_zero
  · simpa using a 2 2 Nat.prime_two two_ne_zero
  · rw [isPrimePow_nat_iff]
    rintro ⟨p, k, hp, hk, h⟩
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow (h ▸ (by norm_num : 2 ∣ 6)))
    have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow (h ▸ (by norm_num : 3 ∣ 6)))
    omega

/-- "It stands still and jumps, at `2, 3, 4, 5, 7, 8, 9, 11`": up to `11` these are all the places
where the staircase rises. -/
theorem jumps : {n ∈ Icc 1 11 | IsPrimePow n} = {2, 3, 4, 5, 7, 8, 9, 11} := by decide +kernel

/-- "The prime number theorem says no more and no less than that `ψ(x)/x` tends to `1`." The first
part is the equivalence, proved from the smallness of the difference and without using that either
side is true. The second part says that it is true. -/
theorem psi : (Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) ↔
      Tendsto (fun x => ψ x / x) atTop (𝓝 1)) ∧
    Tendsto (fun x => ψ x / x) atTop (𝓝 1) := by
  refine ⟨?_, Chebyshev.tendsto_psi_div_atTop⟩
  have d : Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) * Real.log x / x - ψ x / x) atTop (𝓝 0) := by
    have := (Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.sub
      Chebyshev.isLittleO_psi_sub_theta_id).tendsto_div_nhds_zero
    refine this.congr fun x => ?_
    simp only [Pi.sub_apply, id]
    ring
  constructor
  · intro h
    simpa using h.sub d
  · intro h
    simpa using h.add d

/-! ### Four roads -/

/-- "Apart from `2` and `5` every prime ends in `1`, `3`, `7` or `9`." -/
theorem last_digit {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have a : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have b : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h).symm
  omega

lemma coprime_digit {a : ℕ} (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) : a.Coprime 10 := by
  revert a; decide

/-- "So all four roads go on for ever": infinitely many primes end in `1`, in `3`, in `7` and in
`9`. -/
theorem roads {a : ℕ} (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    {p : ℕ | p.Prime ∧ p % 10 = a}.Infinite := by
  have e : a % 10 = a := by revert a; decide
  convert Nat.infinite_setOfPred_prime_and_modEq (by norm_num : 10 ≠ 0) (coprime_digit ha) using 5
  rw [Nat.ModEq, e]

/-- "The four roads share equally in the long run": among the primes up to `x`, the part that ends
in `1` tends to one quarter, and likewise for `3`, `7` and `9`. -/
theorem share {a : ℕ} (ha : a ∈ ({1, 3, 7, 9} : Finset ℕ)) :
    Tendsto (fun x : ℝ => (#{p ∈ Icc 1 ⌊x⌋₊ | p.Prime ∧ p % 10 = a} : ℝ) / π ⌊x⌋₊) atTop
      (𝓝 (1 / 4)) := by
  have e : a % 10 = a := by revert a; decide
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (coprime_digit ha)).div pnt one_ne_zero
  have t : (10).totient = 4 := by decide
  rw [t] at h
  norm_num at h ⊢
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have l : 0 < Real.log x := Real.log_pos (by linarith)
  have x0 : 0 < x := by linarith
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ x0.ne', mul_div_mul_right _ _ l.ne']
  congr 4
  ext p
  simp only [Nat.ModEq, e]

/-- "Apart from `0` there are four functions `χ` on them with `χ(mn) = χ(m)χ(n)`." The last digits
`1, 3, 7, 9` under multiplication are the units modulo `10`. -/
theorem four_functions :
    {χ : (ZMod 10)ˣ → ℂ | χ ≠ 0 ∧ ∀ m n, χ (m * n) = χ m * χ n}.ncard = 4 := by
  have e : {χ : (ZMod 10)ˣ → ℂ | χ ≠ 0 ∧ ∀ m n, χ (m * n) = χ m * χ n} =
      Set.range fun f : (ZMod 10)ˣ →* ℂ => (f : (ZMod 10)ˣ → ℂ) := by
    ext χ
    constructor
    · rintro ⟨h0, h⟩
      obtain ⟨m, hm⟩ := Function.ne_iff.mp h0
      have one : χ 1 = 1 := by
        have := h 1 m
        rw [one_mul] at this
        exact (mul_eq_right₀ hm).mp this.symm
      exact ⟨⟨⟨χ, one⟩, h⟩, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun h => one_ne_zero ((map_one f).symm.trans (congrFun h 1)), map_mul f⟩
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ DFunLike.coe_injective, Set.ncard_univ,
    Nat.card_congr MonoidHom.toHomUnitsMulEquiv.toEquiv,
    Nat.card_congr (MulChar.equivToUnitHom (R := ZMod 10) (R' := ℂ)).symm]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 10

lemma values (χ : DirichletCharacter ℂ 10) : χ 0 = 0 ∧ χ 1 = 1 ∧ χ 2 = 0 ∧ χ 4 = 0 ∧ χ 5 = 0 ∧
    χ 6 = 0 ∧ χ 7 = χ 3 ^ 3 ∧ χ 8 = 0 ∧ χ 9 = χ 3 ^ 2 ∧ χ 3 ^ 4 = 1 := by
  have z (a : ZMod 10) (h : ¬ IsUnit a) : χ a = 0 := χ.map_nonunit h
  refine ⟨z _ (by decide), map_one χ, z _ (by decide), z _ (by decide), z _ (by decide),
    z _ (by decide), ?_, z _ (by decide), ?_, ?_⟩
  · rw [← map_pow]; congr 1
  · rw [← map_pow]; congr 1
  · rw [← map_pow, ← map_one χ]; congr 1

lemma root {z : ℂ} (h : z ^ 4 = 1) : z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have : (z - 1) * ((z + 1) * ((z - Complex.I) * (z + Complex.I))) = 0 := by
    linear_combination h + (1 - z ^ 2) * Complex.I_sq
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at this
  exact this

/-- "One is constant. Another is `+1` on `1` and `9`, and `-1` on `3` and `7`. … The other two take
the values `i` and `-i` on `3` and `7`." For each of `1, -1, i, -i` there is exactly one of the four
functions with that value at `3`; its values at `1, 7, 9` are `1`, the cube and the square. -/
theorem the_four : (∀ χ : DirichletCharacter ℂ 10, (χ 3 = 1 ∨ χ 3 = -1 ∨ χ 3 = Complex.I ∨
      χ 3 = -Complex.I) ∧ χ 1 = 1 ∧ χ 7 = χ 3 ^ 3 ∧ χ 9 = χ 3 ^ 2) ∧
    ∀ z : ℂ, (z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I) →
      ∃! χ : DirichletCharacter ℂ 10, χ 3 = z := by
  classical
  refine ⟨fun χ => ?_, ?_⟩
  · obtain ⟨-, h1, -, -, -, -, h7, -, h9, h⟩ := values χ
    exact ⟨root h, h1, h7, h9⟩
  have inj : Function.Injective fun χ : DirichletCharacter ℂ 10 => χ 3 := by
    intro χ φ h
    replace h : χ 3 = φ 3 := h
    obtain ⟨a0, a1, a2, a4, a5, a6, a7, a8, a9, -⟩ := values χ
    obtain ⟨b0, b1, b2, b4, b5, b6, b7, b8, b9, -⟩ := values φ
    refine MulChar.ext' fun a => ?_
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by
      revert a; decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
  have sub : univ.image (fun χ : DirichletCharacter ℂ 10 => χ 3) ⊆
      {1, -1, Complex.I, -Complex.I} := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    simpa using root (values χ).2.2.2.2.2.2.2.2.2
  have card : #(univ.image (fun χ : DirichletCharacter ℂ 10 => χ 3)) = 4 := by
    rw [card_image_of_injective _ inj, card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 10
  have eq := eq_of_subset_of_card_le sub (card ▸ card_le_four)
  intro z hz
  have : z ∈ univ.image (fun χ : DirichletCharacter ℂ 10 => χ 3) := by rw [eq]; simpa using hz
  obtain ⟨χ, -, h⟩ := mem_image.mp this
  exact ⟨χ, h, fun φ hφ => inj (hφ.trans h.symm)⟩

/-- "Every road is a combination of the four": the function that is `1` on the numbers with the last
digit `a` and `0` on all others is a combination of the four functions. -/
theorem combination {a : ZMod 10} (ha : IsUnit a) (n : ℕ) :
    (if (n : ZMod 10) = a then 1 else 0 : ℂ) =
      ∑ χ : DirichletCharacter ℂ 10, χ a⁻¹ / 4 * χ n := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod 10)
  have t : (10).totient = 4 := by decide
  rw [t] at h
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, h]
  by_cases e : a = n
  · simp [e]
  · simp [e, Ne.symm e]

/-- The partial sums of `L(χ) = ∑ χ(n)/n`. -/
noncomputable def partialL (χ : DirichletCharacter ℂ 10) (N : ℕ) : ℂ :=
  ∑ i ∈ range N, χ ((i + 1 : ℕ) : ZMod 10) / ((i + 1 : ℕ) : ℂ)

/-- One group of ten numbers contributes one bracket. -/
lemma block (χ : DirichletCharacter ℂ 10) (k : ℕ) :
    ∑ i ∈ range 10, χ ((10 * k + i + 1 : ℕ) : ZMod 10) / ((10 * k + i + 1 : ℕ) : ℂ) =
      1 / (10 * k + 1) + χ 3 / (10 * k + 3) + χ 3 ^ 3 / (10 * k + 7) + χ 3 ^ 2 / (10 * k + 9) := by
  obtain ⟨a0, a1, a2, a4, a5, a6, a7, a8, a9, -⟩ := values χ
  have t : (10 : ZMod 10) = 0 := by decide
  have b : χ 10 = 0 := by rw [t, a0]
  have r (i : ℕ) : ((10 * k + i + 1 : ℕ) : ZMod 10) = ((i + 1 : ℕ) : ZMod 10) := by
    push_cast; rw [t]; ring
  simp only [r, sum_range_succ, sum_range_zero]
  push_cast
  norm_num [a1, a2, a4, a5, a6, a7, a8, a9, b, add_assoc]

lemma partial_block (χ : DirichletCharacter ℂ 10) (K : ℕ) : partialL χ (10 * K) =
    ∑ k ∈ range K, (1 / (10 * k + 1) + χ 3 / (10 * k + 3) + χ 3 ^ 3 / (10 * k + 7) +
      χ 3 ^ 2 / (10 * k + 9) : ℂ) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [sum_range_succ, ← ih, ← block, partialL, mul_add, mul_one, sum_range_add]
    rfl

lemma converges {χ : DirichletCharacter ℂ 10} (h : χ 3 ≠ 1) :
    ∃ l : ℂ, Tendsto (partialL χ) atTop (𝓝 l) := by
  have sum0 : ∑ i ∈ range 10, χ ((i + 1 : ℕ) : ZMod 10) = 0 := by
    obtain ⟨a0, a1, a2, a4, a5, a6, a7, a8, a9, a⟩ := values χ
    have b : χ 10 = 0 := by rw [show (10 : ZMod 10) = 0 by decide, a0]
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    norm_num [a1, a2, a4, a5, a6, a7, a8, a9, b]
    have : (χ 3 - 1) * (1 + χ 3 + χ 3 ^ 3 + χ 3 ^ 2) = 0 := by linear_combination a
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h)
  have bound (n : ℕ) : ‖∑ i ∈ range n, χ ((i + 1 : ℕ) : ZMod 10)‖ ≤ 10 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n 10 with k | k
      · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
          fun i _ => χ.norm_le_one _).trans ?_)
        simp only [card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast k.le
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le k
        have t : (10 : ZMod 10) = 0 := by decide
        have r (i : ℕ) : ((10 + i + 1 : ℕ) : ZMod 10) = ((i + 1 : ℕ) : ZMod 10) := by
          push_cast; rw [t, zero_add]
        rw [sum_range_add, sum0, zero_add]
        simp only [r]
        exact ih m (by omega)
  have anti : Antitone fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹ := fun a b hab => by
    simp only
    gcongr
  have lim : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (anti.cauchySeq_series_mul_of_tendsto_zero_of_bounded lim bound)
  refine ⟨l, hl.congr fun n => sum_congr rfl fun i _ => ?_⟩
  rw [Complex.real_smul, div_eq_inv_mul]
  push_cast
  rfl

/-- "`L(χ) = (1 - 1/3 - 1/7 + 1/9) + (1/11 - 1/13 - 1/17 + 1/19) + ⋯`, and every bracket is
positive." -/
theorem bracket (k : ℕ) : 0 < 1 / (10 * k + 1 : ℝ) - 1 / (10 * k + 3) - 1 / (10 * k + 7) +
    1 / (10 * k + 9) := by
  have a : 1 / (10 * k + 1 : ℝ) - 1 / (10 * k + 3) = 2 / ((10 * k + 1) * (10 * k + 3)) := by
    field_simp; ring
  have b : 1 / (10 * k + 7 : ℝ) - 1 / (10 * k + 9) = 2 / ((10 * k + 7) * (10 * k + 9)) := by
    field_simp; ring
  have c : 2 / ((10 * k + 7) * (10 * k + 9) : ℝ) < 2 / ((10 * k + 1) * (10 * k + 3)) := by
    gcongr <;> norm_num
  linarith

lemma re_bracket {χ : DirichletCharacter ℂ 10} (h : χ 3 ≠ 1) (k : ℕ) :
    0 < (1 / (10 * k + 1) + χ 3 / (10 * k + 3) + χ 3 ^ 3 / (10 * k + 7) +
      χ 3 ^ 2 / (10 * k + 9) : ℂ).re := by
  have re (z : ℂ) (m : ℝ) : (z / m).re = z.re / m := Complex.div_ofReal_re z m
  have e : (1 / (10 * k + 1) + χ 3 / (10 * k + 3) + χ 3 ^ 3 / (10 * k + 7) +
      χ 3 ^ 2 / (10 * k + 9) : ℂ).re = 1 / (10 * k + 1) + (χ 3).re / (10 * k + 3) +
        (χ 3 ^ 3).re / (10 * k + 7) + (χ 3 ^ 2).re / (10 * k + 9) := by
    simp only [Complex.add_re, ← re]
    rw [← Complex.one_re, ← re]
    push_cast
    rfl
  rw [e]
  have d : 1 / (10 * k + 9 : ℝ) < 1 / (10 * k + 1) := by gcongr; norm_num
  have i3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
  rcases (the_four.1 χ).1 with c | c | c | c
  · exact absurd c h
  · rw [c]
    have := bracket k
    rw [show ((-1 : ℂ) ^ 3).re = -1 by norm_num, show ((-1 : ℂ) ^ 2).re = 1 by norm_num,
      Complex.neg_re, Complex.one_re, neg_div, neg_div]
    linarith
  · rw [c, i3, Complex.I_sq]
    simp only [Complex.I_re, Complex.neg_re, Complex.one_re, zero_div, neg_zero, neg_div]
    linarith
  · rw [c, show (-Complex.I) ^ 3 = Complex.I by rw [neg_pow, i3]; ring, neg_sq, Complex.I_sq]
    simp only [Complex.I_re, Complex.neg_re, Complex.one_re, zero_div, neg_zero, neg_div]
    linarith

/-- The three functions other than the constant one: the series `L(χ) = ∑ χ(n)/n`, summed in the
order of the numbers, converges, and the real part of its sum is positive. So no `L(χ)` is `0`.
"The real part of their sum, `1 - 1/9 + 1/11 - 1/19 + ⋯`, is positive as well." -/
theorem not_zero {χ : DirichletCharacter ℂ 10} (h : χ 3 ≠ 1) :
    ∃ l : ℂ, Tendsto (partialL χ) atTop (𝓝 l) ∧ 0 < l.re := by
  obtain ⟨l, hl⟩ := converges h
  refine ⟨l, hl, (re_bracket h 0).trans_le ?_⟩
  have sub : Tendsto (fun K : ℕ => (partialL χ (10 * K)).re) atTop (𝓝 l.re) :=
    (Complex.continuous_re.tendsto l).comp
      (hl.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 10)))
  refine ge_of_tendsto sub ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  rw [partial_block, Complex.re_sum]
  exact single_le_sum (f := fun k : ℕ => (1 / (10 * k + 1) + χ 3 / (10 * k + 3) +
    χ 3 ^ 3 / (10 * k + 7) + χ 3 ^ 2 / (10 * k + 9) : ℂ).re)
    (fun k _ => (re_bracket h k).le) (mem_range.mpr hK)

/-- The display for the function that is `-1` on `3` and `7`: the brackets, added in their order,
have the sum `L(χ)`. -/
theorem display {χ : DirichletCharacter ℂ 10} (h : χ 3 = -1) :
    ∃ l : ℂ, Tendsto (partialL χ) atTop (𝓝 l) ∧
      Tendsto (fun K : ℕ => ∑ k ∈ range K, (1 / (10 * k + 1) - 1 / (10 * k + 3) -
        1 / (10 * k + 7) + 1 / (10 * k + 9) : ℂ)) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := converges (χ := χ) (by rw [h]; norm_num)
  refine ⟨l, hl, (hl.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 10))).congr fun K => ?_⟩
  simp only [Function.comp, id]
  rw [partial_block]
  refine sum_congr rfl fun k _ => ?_
  rw [h]
  ring

/-- "For the constant `χ` it is infinite": the sum of `1/n` over the numbers that end in `1`, `3`,
`7` or `9` has no bound. -/
theorem constant : Tendsto (fun N => (partialL 1 N).re) atTop atTop := by
  have ns := Real.not_summable_indicator_one_div_natCast (by norm_num : 10 ≠ 0) 1
  have e (i : ℕ) : ((1 : DirichletCharacter ℂ 10) ((i + 1 : ℕ) : ZMod 10) / ((i + 1 : ℕ) : ℂ)).re =
      (if IsUnit ((i + 1 : ℕ) : ZMod 10) then 1 else 0) / ((i + 1 : ℕ) : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
    split_ifs with h
    · rw [MulChar.one_apply h, Complex.one_re]
    · rw [MulChar.map_nonunit _ h, Complex.zero_re]
  have t : (fun N => (partialL 1 N).re) = fun N => ∑ i ∈ range N,
      (if IsUnit ((i + 1 : ℕ) : ZMod 10) then (1 : ℝ) else 0) / ((i + 1 : ℕ) : ℝ) := by
    ext N; rw [partialL, Complex.re_sum]; exact sum_congr rfl fun i _ => e i
  rw [t, ← not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => by positivity]
  intro s
  refine ns ((summable_nat_add_iff 1).mp (s.of_nonneg_of_le (fun i => ?_) fun i => ?_))
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · rw [Set.indicator_apply]
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a ▸ isUnit_one) b
    · positivity
    · simp

/-- "That they share the primes equally in the long run needs the same for all `1 + it`": `L(χ)` has
no zero on the line where the real part is one. At `1` itself the constant function is left out. -/
theorem line_characters (χ : DirichletCharacter ℂ 10) (t : ℝ) (h : χ ≠ 1 ∨ t ≠ 0) :
    DirichletCharacter.LFunction χ (1 + t * Complex.I) ≠ 0 := by
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (h.imp_right fun ht e => ht ?_)
    (by simp)
  simpa using e

end Arche.Developments.Treatises.Primes
