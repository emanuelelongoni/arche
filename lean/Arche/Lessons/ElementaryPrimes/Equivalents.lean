import Mathlib
import Arche.Lessons.ElementaryPrimes.Defs
import Arche.Lessons.ElementaryPrimes.MangoldtSums
import Arche.Lessons.ArithmeticFunctions.DivisorAverage
import Arche.Lessons.ArithmeticFunctions.MoebiusSum

/-! Four forms of the prime number theorem: nt.elementary-primes.equivalents.proof.
Every implication is a theorem from its hypothesis alone. No form of the prime number theorem
is imported from another file or used. -/

namespace Arche.Lessons.ElementaryPrimes.Equivalents
open Finset Real Filter Topology
open Arche.Lessons.ElementaryPrimes.Defs
open ArithmeticFunctions.HarmonicSum (H gamma)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Chebyshev
noncomputable section

/-- Statement (1). -/
def Pi1 : Prop := Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1)
/-- Statement (2). -/
def Theta1 : Prop := Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1)
/-- Statement (3). -/
def Psi1 : Prop := Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1)
/-- Statement (4). -/
def Moeb0 : Prop := Tendsto (fun x : ℝ => M x / x) atTop (𝓝 0)

/-! ### Step 1 -/

lemma theta_le (x : ℝ) : θ x ≤ Nat.primeCounting ⌊x⌋₊ * log x := by
  rw [Chebyshev.theta_eq_sum_primesLE, ← Nat.primesLE_card_eq_primeCounting, ← nsmul_eq_mul,
    ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h, pp⟩ := Nat.mem_primesLE.mp hp
  exact log_le_log (by exact_mod_cast pp.pos) ((Nat.le_floor_iff' pp.ne_zero).mp h)

/-- The primes between `x ^ r` and `x`, with `r = 1 - ε`. -/
lemma le_theta {x r : ℝ} (hx : 1 < x) (r0 : 0 < r) :
    r * log x * (Nat.primeCounting ⌊x⌋₊ - x ^ r) ≤ θ x := by
  have l := log_pos hx
  have xr : 0 ≤ x ^ r := by positivity
  set P := Nat.primesLE ⌊x⌋₊
  have hc : (P.card : ℝ) - x ^ r ≤ (P.filter fun p : ℕ => x ^ r < p).card := by
    have h := card_filter_add_card_filter_not (s := P) (fun p : ℕ => x ^ r < p)
    have h2 : ((P.filter fun p : ℕ => ¬ x ^ r < p).card : ℝ) ≤ x ^ r := by
      refine le_trans ?_ (Nat.floor_le xr)
      have : (P.filter fun p : ℕ => ¬ x ^ r < p).card ≤ (Icc 1 ⌊x ^ r⌋₊).card := by
        refine card_le_card fun p hp => ?_
        obtain ⟨hp, h⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, Nat.le_floor (not_lt.mp h)⟩
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have h' : ((P.filter fun p : ℕ => x ^ r < p).card : ℝ) +
      (P.filter fun p : ℕ => ¬ x ^ r < p).card = P.card := by exact_mod_cast h
    linarith
  rw [← Nat.primesLE_card_eq_primeCounting, Chebyshev.theta_eq_sum_primesLE]
  calc _ ≤ r * log x * (P.filter fun p : ℕ => x ^ r < p).card :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ∑ p ∈ P.filter fun p : ℕ => x ^ r < p, r * log x := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ P.filter fun p : ℕ => x ^ r < p, log p := by
        refine sum_le_sum fun p hp => ?_
        rw [← log_rpow (by linarith)]
        exact log_le_log (by positivity) (mem_filter.mp hp).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun p _ _ => log_natCast_nonneg p

/-- The two inequalities between the quotients. -/
lemma quotients {x r : ℝ} (hx : 1 < x) (r0 : 0 < r) :
    θ x / x ≤ Nat.primeCounting ⌊x⌋₊ * log x / x ∧
      Nat.primeCounting ⌊x⌋₊ * log x / x ≤ 1 / r * (θ x / x) + log x / x ^ (1 - r) := by
  have x0 : 0 < x := by linarith
  refine ⟨by gcongr; exact theta_le x, ?_⟩
  have h := le_theta hx r0
  have e : log x / x ^ (1 - r) = x ^ r * log x / x := by
    rw [rpow_sub x0, rpow_one]
    field_simp
  rw [e, ← mul_div_assoc, ← add_div]
  gcongr
  have : 1 / r * (r * log x * (Nat.primeCounting ⌊x⌋₊ - x ^ r)) ≤ 1 / r * θ x := by gcongr
  have e2 : 1 / r * (r * log x * (Nat.primeCounting ⌊x⌋₊ - x ^ r)) =
    Nat.primeCounting ⌊x⌋₊ * log x - x ^ r * log x := by field_simp
  linarith

lemma small_log {r : ℝ} (hr : r < 1) :
    Tendsto (fun x : ℝ => log x / x ^ (1 - r)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero

/-- (2) implies (1). -/
theorem pi_of_theta (h : Theta1) : Pi1 := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [h.eventually (lt_mem_nhds hc), eventually_gt_atTop 1] with x h1 hx
    exact h1.trans_le (quotients hx one_pos).1
  · obtain ⟨r, hr, hr1⟩ := exists_between (inv_lt_one_of_one_lt₀ hc)
    have r0 : 0 < r := (inv_pos.mpr (by linarith)).trans hr
    have t : Tendsto (fun x : ℝ => 1 / r * (θ x / x) + log x / x ^ (1 - r)) atTop (𝓝 (1 / r)) := by
      simpa using (h.const_mul (1 / r)).add (small_log hr1)
    have : 1 / r < c := by
      rw [one_div]; exact inv_lt_of_inv_lt₀ (by linarith) hr
    filter_upwards [t.eventually (gt_mem_nhds this), eventually_gt_atTop 1] with x h1 hx
    exact (quotients hx r0).2.trans_lt h1

/-- (1) implies (2). -/
theorem theta_of_pi (h : Pi1) : Theta1 := by
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hc one_pos)
    have r0 : 0 < r := (le_max_right _ _).trans_lt hr
    have t : Tendsto (fun x : ℝ => r * (Nat.primeCounting ⌊x⌋₊ * log x / x -
        log x / x ^ (1 - r))) atTop (𝓝 r) := by
      simpa using (h.sub (small_log hr1)).const_mul r
    filter_upwards [t.eventually (lt_mem_nhds ((le_max_left _ _).trans_lt hr)),
      eventually_gt_atTop 1] with x h1 hx
    refine h1.trans_le ?_
    have := mul_le_mul_of_nonneg_left (quotients hx r0).2 r0.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel r0.ne', one_mul] at this
    linarith
  · filter_upwards [h.eventually (gt_mem_nhds hc), eventually_gt_atTop 1] with x h1 hx
    exact (quotients hx one_pos).1.trans_lt h1

/-! ### Step 2 -/

/-- Only the primes up to `√x` count, and each contributes at most `log x`. -/
lemma psi_sub_theta {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ψ x - θ x ∧ ψ x - θ x ≤ √x * log x := by
  have x0 : 0 < x := by linarith
  set N := ⌊x⌋₊ with hN
  have hN1 : N ≠ 0 := Nat.one_le_iff_ne_zero.mp (Nat.le_floor (by simpa using hx))
  have lN : log N ≤ log x := log_le_log (by positivity) (Nat.floor_le x0.le)
  have e : ψ x - θ x = ∑ p ∈ Nat.primesLE N, (((p.log N : ℕ) : ℝ) - 1) * log p := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_sum_mul_log_prime,
      Chebyshev.theta_eq_sum_primesLE, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  have one (p) (hp : p ∈ Nat.primesLE N) : (1:ℝ) ≤ ((p.log N : ℕ) : ℝ) := by
    obtain ⟨h, pp⟩ := Nat.mem_primesLE.mp hp
    exact_mod_cast Nat.log_pos pp.one_lt h
  rw [e]
  constructor
  · exact sum_nonneg fun p hp => mul_nonneg (by linarith [one p hp]) (log_natCast_nonneg p)
  have hz : ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => (p:ℝ) ≤ √x),
      (((p.log N : ℕ) : ℝ) - 1) * log p =
      ∑ p ∈ Nat.primesLE N, (((p.log N : ℕ) : ℝ) - 1) * log p := by
    refine sum_subset (filter_subset _ _) fun p hp h => ?_
    simp only [mem_filter, hp, true_and, not_le] at h
    have h2 : N < p ^ 2 := by
      have := (sqrt_lt' (by linarith [sqrt_nonneg x])).mp h
      rw [hN, Nat.floor_lt x0.le]
      exact_mod_cast this
    have : p.log N < 2 := Nat.log_lt_of_lt_pow hN1 h2
    have h1 := one p hp
    have : p.log N = 1 := by
      have : 1 ≤ p.log N := by exact_mod_cast h1
      omega
    simp [this]
  rw [← hz]
  calc _ ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ => (p:ℝ) ≤ √x), log x := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h, pp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
        have : ((p.log N : ℕ) : ℝ) * log p ≤ log N := by
          rw [← log_pow]
          exact log_le_log (by have := pp.pos; positivity)
            (by exact_mod_cast Nat.pow_log_le_self p hN1)
        linarith [log_natCast_nonneg p]
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (log_nonneg hx)
        refine le_trans ?_ (Nat.floor_le (sqrt_nonneg x))
        have : ((Nat.primesLE N).filter (fun p : ℕ => (p:ℝ) ≤ √x)).card ≤ (Icc 1 ⌊√x⌋₊).card := by
          refine card_le_card fun p hp => ?_
          obtain ⟨hp, h⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, Nat.le_floor h⟩
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        exact_mod_cast this

lemma psi_theta_close : Tendsto (fun x : ℝ => ψ x / x - θ x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x ^ (1 - (1/2:ℝ))) atTop (𝓝 0) :=
    small_log (by norm_num)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [← sub_div]
    exact div_nonneg (psi_sub_theta hx).1 (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have x0 : 0 < x := by linarith
    rw [← sub_div, div_le_iff₀ x0]
    refine (psi_sub_theta hx).2.trans (le_of_eq ?_)
    rw [show (1 - (1/2:ℝ)) = 1/2 by norm_num, ← sqrt_eq_rpow]
    have := sqrt_pos.mpr x0
    rw [div_mul_eq_mul_div, eq_div_iff this.ne']
    linear_combination log x * mul_self_sqrt x0.le

/-- (3) implies (2). -/
theorem theta_of_psi (h : Psi1) : Theta1 := by
  simpa [Theta1] using Tendsto.sub h psi_theta_close

/-- (2) implies (3). -/
theorem psi_of_theta (h : Theta1) : Psi1 := by
  simpa [Psi1] using Tendsto.add h psi_theta_close

/-- `ψ(x)/x → 1` implies `ϑ(x)/x → 1` and `π(x) ln x / x → 1`. -/
theorem of_psi (h : Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1) :=
  ⟨theta_of_psi h, pi_of_theta (theta_of_psi h)⟩

/-! ### Step 3 -/

lemma abs_mu (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

/-- `∑ μ(n) ⌊x/n⌋ = 1`. -/
lemma mu_floor {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * ⌊x / n⌋₊ = 1 := by
  have h := pairs x (fun d _ => (μ d : ℝ))
  simp only [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul] at h
  rw [sum_congr rfl fun n _ => mul_comm (μ n : ℝ) _, ← h]
  have : ∀ m ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
    intro m hm
    have := ArithmeticFunctions.MoebiusSum.divisorSum m (mem_Ioc.mp hm).1
    rw [← Int.cast_sum, this]
    split <;> simp
  rw [sum_congr rfl this, sum_ite_eq']
  exact ite_eq_left (mem_Ioc.mpr ⟨one_pos, Nat.le_floor (by simpa using hx)⟩)

lemma floor_card_le {x : ℝ} (hx : 0 ≤ x) : ∑ _n ∈ Ioc 0 ⌊x⌋₊, (1:ℝ) ≤ x := by
  simpa using Nat.floor_le hx

lemma mu_recip {x : ℝ} (hx : 1 ≤ x) : |∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (x / n)| ≤ 2 * x := by
  have e : ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (x / n) =
      1 + ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (x / n - ⌊x / n⌋₊) := by
    rw [← mu_floor hx, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have b : |∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (x / n - ⌊x / n⌋₊)| ≤ x := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun n _ => ?_)
      (floor_card_le (by linarith)))
    rw [abs_mul]
    have h0 : 0 ≤ x / n := by positivity
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (x / n)
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mu n)).trans
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  linarith

/-- `μ · log = - μ * Λ`, obtained from `Λ = -(μ · log) * 1` by convolution with `μ`. -/
lemma mu_log (n : ℕ) :
    (μ n : ℝ) * log n = -∑ d ∈ n.divisors, (μ d : ℝ) * Λ (n / d) := by
  let g : ArithmeticFunction ℝ := ⟨fun n => (μ n : ℝ) * log n, by simp⟩
  have h : g * ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = -Λ := by
    ext m
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  have h2 : g = -((μ : ArithmeticFunction ℝ) * Λ) := by
    calc g = g * ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ) := by
          rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [h]; ring
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) h2
  simp only [neg_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => (μ : ArithmeticFunction ℝ) a * Λ b)] at this
  simpa [g] using this

/-- The formula for `M(x) ln x`. -/
lemma M_log {x : ℝ} (hx : 1 ≤ x) :
    M x * log x = ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * log (x / n) -
      ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * ψ (x / n) := by
  have h : ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * ψ (x / n) =
      -∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * log n := by
    rw [sum_congr rfl fun n _ => mu_log n, sum_neg_distrib, neg_neg,
      pairs x (fun d k => (μ d : ℝ) * Λ k)]
    exact sum_congr rfl fun n _ => by rw [Chebyshev.psi, mul_sum]
  rw [h, sub_neg_eq_add, ← sum_add_distrib, M, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have := (mem_upTo hn).1
  rw [log_div (by linarith) (by linarith)]
  ring

/-- `∑ ln(x/n) ≤ x`. -/
lemma log_quot {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log (x / n) ≤ x := by
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hN' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have h := (MangoldtSums.sum_log_nat hN).1
  have e : ∑ n ∈ Ioc 0 ⌊x⌋₊, log (x / n) = ⌊x⌋₊ * log x - ∑ n ∈ Ioc 0 ⌊x⌋₊, log (n:ℝ) := by
    rw [sum_congr rfl (g := fun n : ℕ => log x - log (n:ℝ)) fun n hn => by
      have := (mem_upTo hn).1
      rw [log_div (by linarith) (by linarith)], sum_sub_distrib]
    simp
  have k := log_le_sub_one_of_pos (show 0 < x / ⌊x⌋₊ by positivity)
  rw [log_div (by linarith) (by linarith)] at k
  have k' := mul_le_mul_of_nonneg_left k (by linarith : (0:ℝ) ≤ ⌊x⌋₊)
  have : (⌊x⌋₊:ℝ) * (x / ⌊x⌋₊ - 1) = x - ⌊x⌋₊ := by field_simp
  rw [e]
  linarith

/-- From (3): an error `ε y + c` for all `y ≥ 1`. -/
lemma psi_error (h : Psi1) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y : ℝ, 1 ≤ y → |ψ y - y| ≤ ε * y + c := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε he)
  refine ⟨6 * |Y|, by positivity, fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  rcases le_total Y y with h1 | h1
  · have := hY y h1
    rw [Real.dist_eq] at this
    have e : ψ y - y = (ψ y / y - 1) * y := by field_simp
    rw [e, abs_mul, abs_of_pos y0]
    nlinarith [abs_nonneg Y]
  · have p0 := Chebyshev.psi_nonneg y
    have p1 := MangoldtSums.psi_le hy
    have : y ≤ |Y| := h1.trans (le_abs_self Y)
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith

lemma harmonic {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, 1 / (n:ℝ) ≤ 1 + log x :=
  (ArithmeticFunctions.HarmonicSum.simple hx).2

/-- (3) implies (4). -/
theorem moebius_of_psi (h : Psi1) : Moeb0 := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨c, c0, hc⟩ := psi_error h (half_pos hδ)
  have t : Tendsto (fun x : ℝ => (3 + δ / 2 + c) / log x) atTop (𝓝 0) :=
    tendsto_log_atTop.const_div_atTop _
  filter_upwards [t.eventually (gt_mem_nhds (half_pos hδ)), eventually_gt_atTop 1] with x ht hx1
  have hx := hx1.le
  have x0 : 0 < x := by linarith
  have l := log_pos hx1
  have b1 : |∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * log (x / n)| ≤ x := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun n hn => ?_) (log_quot hx))
    have := log_nonneg (one_le_div hn)
    rw [abs_mul, abs_of_nonneg this]
    exact mul_le_of_le_one_left this (abs_mu n)
  have b2 : |∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * ψ (x / n)| ≤
      2 * x + (δ / 2 * x * (1 + log x) + c * x) := by
    have e : ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * ψ (x / n) =
        ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (x / n) +
          ∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ) * (ψ (x / n) - x / n) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (mu_recip hx) ?_)
    calc _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (δ / 2 * x * (1 / n) + c * 1) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mu n)).trans
            ((hc _ (one_le_div hn)).trans (le_of_eq (by ring)))
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          gcongr
          · exact harmonic hx
          · exact floor_card_le x0.le
  have key : |M x| * log x ≤ x * (3 + δ / 2 + c) + δ / 2 * (x * log x) := by
    rw [← abs_of_pos l, ← abs_mul, abs_of_pos l, M_log hx]
    refine (abs_sub _ _).trans ?_
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos x0, div_lt_iff₀ x0]
  rw [div_lt_iff₀ l] at ht
  refine lt_of_mul_lt_mul_right ?_ l.le
  nlinarith

/-! ### Step 4 -/

/-- The function `f = ln - τ + 2γ`. -/
def f (n : ℕ) : ℝ := log n - n.divisors.card + 2 * gamma
/-- The sums of `f`. -/
def F (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n
/-- The constant in the bound for `F`. -/
def K : ℝ := 9 + 2 * |gamma|

lemma K_nonneg : 0 ≤ K := by unfold K; positivity

theorem F_bound {x : ℝ} (hx : 1 ≤ x) : |F x| ≤ K * √x := by
  have s1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have x0 : 0 < x := by linarith
  have h1 := MangoldtSums.sum_log_abs hx
  have h2 := ArithmeticFunctions.DivisorAverage.hyperbola hx
  have h3 : 1 + log x ≤ 3 * √x := by
    have := log_le_sub_one_of_pos (sqrt_pos.mpr x0)
    rw [log_sqrt x0.le] at this
    linarith
  have h4 : |2 * gamma * (⌊x⌋₊ - x)| ≤ 2 * |gamma| * √x := by
    rw [abs_mul, abs_mul, abs_two]
    have := Nat.floor_le x0.le
    have := Nat.lt_floor_add_one x
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have e : F x = (∑ n ∈ Ioc 0 ⌊x⌋₊, log (n:ℝ) - (x * log x - x)) -
      ((ArithmeticFunctions.DivisorAverage.D ⌊x⌋₊ : ℝ) - x * log x - (2 * gamma - 1) * x) +
        2 * gamma * (⌊x⌋₊ - x) := by
    unfold F f ArithmeticFunctions.DivisorAverage.D
    rw [show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext; simp [Nat.succ_le_iff], sum_add_distrib,
      sum_sub_distrib]
    push_cast
    simp only [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
    ring
  rw [e, K]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub (∑ n ∈ Ioc 0 ⌊x⌋₊, log (n:ℝ) - (x * log x - x))
    ((ArithmeticFunctions.DivisorAverage.D ⌊x⌋₊ : ℝ) - x * log x - (2 * gamma - 1) * x)
  linarith

/-! ### Step 5 -/

/-- `μ * f = Λ - 1 + 2γ ε₁`. -/
lemma mu_conv {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (μ d : ℝ) * f (n / d) = Λ n - 1 + if n = 1 then 2 * gamma else 0 := by
  have a : ∑ d ∈ n.divisors, (μ d : ℝ) * log ((n / d : ℕ) : ℝ) = Λ n := by
    have := congrArg (fun F : ArithmeticFunction ℝ => F n)
      ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
    simp only [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => (μ : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)] at this
    simpa using this
  have b : ∑ d ∈ n.divisors, (μ d : ℝ) * ((n / d).divisors.card : ℝ) = 1 := by
    have h : (μ : ArithmeticFunction ℝ) * (((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) *
        ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) =
          ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) := by
      rw [← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
    have := congrArg (fun F : ArithmeticFunction ℝ => F n) h
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun a b => (μ : ArithmeticFunction ℝ) a * (((ζ : ArithmeticFunction ℕ) :
        ArithmeticFunction ℝ) * ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) b)] at this
    rw [show ((ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) n = 1 by simp [hn.ne']] at this
    rw [← this]
    refine sum_congr rfl fun d hd => ?_
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    congr 1
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_congr rfl fun k hk => by simp [(Nat.pos_of_mem_divisors hk).ne']
  have c : ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
    rw [← Int.cast_sum, ArithmeticFunctions.MoebiusSum.divisorSum n hn]
    split <;> simp
  have e : ∀ d ∈ n.divisors, (μ d : ℝ) * f (n / d) = (μ d : ℝ) * log ((n / d : ℕ) : ℝ) -
      (μ d : ℝ) * ((n / d).divisors.card : ℝ) + (μ d : ℝ) * (2 * gamma) :=
    fun d _ => by unfold f; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, a, b, ← sum_mul, c]
  split <;> simp

/-- The convolution summed up to `x`. -/
lemma psi_pairs {x : ℝ} (hx : 1 ≤ x) : ψ x - ⌊x⌋₊ + 2 * gamma =
    ∑ a ∈ Ioc 0 ⌊x⌋₊, ∑ b ∈ Ioc 0 ⌊x / a⌋₊, (μ a : ℝ) * f b := by
  rw [← pairs x (fun a b => (μ a : ℝ) * f b),
    sum_congr rfl fun n hn => mu_conv (mem_Ioc.mp hn).1, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq', ite_eq_left (mem_Ioc.mpr ⟨one_pos, Nat.le_floor (by simpa using hx)⟩)]
  simp [Chebyshev.psi]

lemma sum_inv_sqrt (N : ℕ) : ∑ a ∈ Ioc 0 N, 1 / √(a:ℝ) ≤ 2 * √(N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N)]
    have s0 : 0 < √((N + 1 : ℕ) : ℝ) := sqrt_pos.mpr (by positivity)
    have s := sq_sqrt (show (0:ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity)
    have t := sq_sqrt (show (0:ℝ) ≤ (N : ℝ) by positivity)
    have : 1 / √((N + 1 : ℕ) : ℝ) ≤ 2 * √((N + 1 : ℕ) : ℝ) - 2 * √(N : ℝ) := by
      rw [div_le_iff₀ s0]
      push_cast at s ⊢
      nlinarith [sq_nonneg (√((N:ℝ) + 1) - √(N:ℝ))]
    linarith

/-- Split the pairs at `b ≤ B` and `b > B`. -/
lemma split_pairs {x : ℝ} {B : ℕ} (hB : 1 ≤ B) (hx : (B:ℝ) ≤ x) :
    ψ x - ⌊x⌋₊ + 2 * gamma = ∑ b ∈ Ioc 0 B, f b * M (x / b) +
      ∑ a ∈ Ioc 0 ⌊x / B⌋₊, (μ a : ℝ) * (F (x / a) - F B) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have x0 : 0 < x := by linarith
  rw [psi_pairs (by linarith)]
  have e : ∀ a b : ℕ, (μ a : ℝ) * f b = (if b ≤ B then (μ a : ℝ) * f b else 0) +
      if B < b then (μ a : ℝ) * f b else 0 := by
    intro a b
    rcases le_or_gt b B with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_ge]
  simp_rw [fun (a : ℕ) (s : Finset ℕ) => sum_congr (rfl : s = s) fun b _ => e a b,
    sum_add_distrib]
  congr 1
  · rw [swapPairs x (fun a b => if b ≤ B then (μ a : ℝ) * f b else 0)]
    symm
    refine sum_subset_zero_on_sdiff (fun b hb => ?_) (fun b hb => ?_) fun b hb => ?_
    · obtain ⟨h0, h1⟩ := mem_Ioc.mp hb
      exact mem_Ioc.mpr ⟨h0, Nat.le_floor ((Nat.cast_le.mpr h1).trans hx)⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hb
      have : ¬ b ≤ B := fun h => h2 (mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, h⟩)
      simp [this]
    · simp only [(mem_Ioc.mp hb).2, ite_true]
      rw [M, mul_sum]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  · symm
    refine sum_subset_zero_on_sdiff (fun a ha => ?_) (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨h0, h1⟩ := mem_Ioc.mp ha
      exact mem_Ioc.mpr ⟨h0, h1.trans (Nat.floor_mono (div_le_self x0.le hB'))⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
      have a0 : (0:ℝ) < a := by exact_mod_cast (mem_Ioc.mp h1).1
      have h3 : x / B < a := by
        by_contra h
        exact h2 (mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, Nat.le_floor (not_lt.mp h)⟩)
      refine sum_eq_zero fun b hb => ite_eq_right ?_
      have := (mem_upTo hb).2
      rw [le_div_iff₀ a0] at this
      rw [div_lt_iff₀ (by linarith)] at h3
      intro hlt
      have : (B:ℝ) < b := by exact_mod_cast hlt
      nlinarith
    · have a0 : (0:ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
      have h := (mem_upTo ha).2
      have hBa : B ≤ ⌊x / a⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ a0]
        rw [le_div_iff₀ (by linarith)] at h
        linarith
      rw [← sum_filter, show (Ioc 0 ⌊x / a⌋₊).filter (fun b => B < b) = Ioc B ⌊x / a⌋₊ by
        ext b; simp only [mem_filter, mem_Ioc]; omega, ← mul_sum]
      congr 1
      unfold F
      rw [Nat.floor_natCast, ← sum_Ioc_consecutive _ (Nat.zero_le B) hBa]
      ring

/-- The bound for the pairs with `b > B`. -/
lemma tail_bound {x : ℝ} {B : ℕ} (hB : 1 ≤ B) (hx : (B:ℝ) ≤ x) :
    |∑ a ∈ Ioc 0 ⌊x / B⌋₊, (μ a : ℝ) * (F (x / a) - F B)| ≤ 3 * K * x / √B := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have x0 : 0 < x := by linarith
  have sB : 0 < √(B:ℝ) := sqrt_pos.mpr (by linarith)
  have k0 := K_nonneg
  calc _ ≤ ∑ a ∈ Ioc 0 ⌊x / B⌋₊, (K * √x * (1 / √(a:ℝ)) + K * √B * 1) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
        have a0 : (0:ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
        have h := (mem_upTo ha).2
        have h1 : 1 ≤ x / a := by
          rw [le_div_iff₀ a0]
          have := div_le_self x0.le hB'
          linarith
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mu a)).trans
          ((abs_sub _ _).trans ?_)
        have := F_bound h1
        rw [sqrt_div x0.le] at this
        have h2 := F_bound hB'
        have e : K * √x * (1 / √(a:ℝ)) = K * (√x / √a) := by ring
        linarith
    _ ≤ K * √x * (2 * √(x / B)) + K * √B * (x / B) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr
        · refine (sum_inv_sqrt _).trans ?_
          gcongr
          exact Nat.floor_le (by positivity)
        · exact floor_card_le (by positivity)
    _ = _ := by
        rw [sqrt_div x0.le]
        have a := mul_self_sqrt x0.le
        have b := mul_self_sqrt (show (0:ℝ) ≤ B by linarith)
        have h1 : K * √x * (2 * (√x / √B)) = 2 * K * x / √B := by
          rw [← mul_div_assoc, ← mul_div_assoc]
          congr 1
          linear_combination 2 * K * a
        have h2 : K * √B * (x / B) = K * x / √B := by
          rw [← mul_div_assoc, div_eq_div_iff (by linarith) sB.ne']
          linear_combination K * x * b
        rw [h1, h2, ← add_div]
        congr 1
        ring

/-- (4) implies (3). -/
theorem psi_of_moebius (h : Moeb0) : Psi1 := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have t0 : Tendsto (fun B : ℕ => 3 * K / √(B:ℝ)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  obtain ⟨B, hB1, hB⟩ :=
    ((t0.eventually (gt_mem_nhds (half_pos hδ))).and (eventually_ge_atTop 1)).exists
  have t1 : Tendsto (fun x : ℝ => ∑ b ∈ Ioc 0 B, f b * (M (x / b) / x)) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∑ b ∈ Ioc 0 B, f b * 0 by simp]
    refine tendsto_finsetSum _ fun b hb => Tendsto.const_mul _ ?_
    have b0 : (0:ℝ) < b := by exact_mod_cast (mem_Ioc.mp hb).1
    have := (h.comp (tendsto_id.atTop_div_const b0)).mul_const ((b:ℝ)⁻¹)
    rw [zero_mul] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [Function.comp_apply, id]
    field_simp
  have t2 : Tendsto (fun x : ℝ => |∑ b ∈ Ioc 0 B, f b * (M (x / b) / x)| +
      (1 + 2 * |gamma|) / x) atTop (𝓝 0) := by
    simpa using t1.abs.add (tendsto_id.const_div_atTop (1 + 2 * |gamma|))
  filter_upwards [t2.eventually (gt_mem_nhds (half_pos hδ)), eventually_ge_atTop (B:ℝ)]
    with x h2 hx
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have x0 : 0 < x := by linarith
  have s := split_pairs hB hx
  have tb := tail_bound hB hx
  set T := ∑ a ∈ Ioc 0 ⌊x / B⌋₊, (μ a : ℝ) * (F (x / a) - F B)
  have e1 : ∑ b ∈ Ioc 0 B, f b * M (x / b) = x * ∑ b ∈ Ioc 0 B, f b * (M (x / b) / x) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by field_simp
  rw [e1] at s
  set G := ∑ b ∈ Ioc 0 B, f b * (M (x / b) / x)
  have e : ψ x - x = x * G + T + ((⌊x⌋₊ - x) - 2 * gamma) := by linarith
  have r : |((⌊x⌋₊:ℝ) - x) - 2 * gamma| ≤ 1 + 2 * |gamma| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    have := Nat.floor_le x0.le
    have := Nat.lt_floor_add_one x
    have : |(⌊x⌋₊:ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have b : |ψ x - x| ≤ x * |G| + 3 * K * x / √B + (1 + 2 * |gamma|) := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ tb)) r)
    rw [abs_mul, abs_of_pos x0]
  rw [Real.dist_eq, show ψ x / x - 1 = (ψ x - x) / x by field_simp, abs_div, abs_of_pos x0,
    div_lt_iff₀ x0]
  have q1 := mul_lt_mul_of_pos_right h2 x0
  have q2 := mul_lt_mul_of_pos_right hB1 x0
  rw [add_mul, div_mul_cancel₀ _ x0.ne'] at q1
  rw [div_mul_eq_mul_div] at q2
  linarith

/-- nt.elementary-primes.equivalents.proof. The equivalence of the four statements. Each of the
implications `pi_of_theta`, `theta_of_pi`, `theta_of_psi`, `psi_of_theta`, `moebius_of_psi` and
`psi_of_moebius` is proved from its hypothesis alone. -/
theorem equivalents : List.TFAE [
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1),
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1),
    Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1),
    Tendsto (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊x⌋₊, (μ n : ℝ)) / x) atTop (𝓝 0)] := by
  tfae_have 1 → 2 := theta_of_pi
  tfae_have 2 → 1 := pi_of_theta
  tfae_have 2 → 3 := psi_of_theta
  tfae_have 3 → 2 := theta_of_psi
  tfae_have 3 → 4 := moebius_of_psi
  tfae_have 4 → 3 := psi_of_moebius
  tfae_finish

end
end Arche.Lessons.ElementaryPrimes.Equivalents
