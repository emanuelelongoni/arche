import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SyrupAndWater

/-!
Certificates for the drills of `library/drills/dev.ana.exchange.limits.syrup-and-water.yaml`.

A table is a function `a : ℕ → ℕ → ℝ`, with the entry `a m n` for `m, n = 1, 2, 3, …`. The entries for
`m = 0` or `n = 0` play no part.
-/

open Filter Topology Set

/-! ### Two edges and a corner -/

/-- `L` is the limit of the table `a m n` if first `n → ∞` and then `m → ∞`: for each `m ≥ 1` the
entries converge for `n → ∞`, and these limits converge to `L`. -/
def InnerThenOuter (a : ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ m ≥ 1, Tendsto (fun n => a m n) atTop (𝓝 (b m))) ∧ Tendsto b atTop (𝓝 L)

/-- There is at most one limit in a given order. -/
theorem InnerThenOuter.unique {a : ℕ → ℕ → ℝ} {L L' : ℝ} (h : InnerThenOuter a L)
    (h' : InnerThenOuter a L') : L = L' := by
  obtain ⟨b, hb, hL⟩ := h
  obtain ⟨c, hc, hL'⟩ := h'
  refine tendsto_nhds_unique (hL.congr' ?_) hL'
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact tendsto_nhds_unique (hb m hm) (hc m hm)

/-- If the limit in a given order is found, it is the only one. -/
theorem InnerThenOuter.iff {a : ℕ → ℕ → ℝ} {L : ℝ} (h : InnerThenOuter a L) (L' : ℝ) :
    InnerThenOuter a L' ↔ L' = L :=
  ⟨fun h' => h'.unique h, fun e => e ▸ h⟩

/-- `(p k + q) / (r k + s) → p / r` for `k → ∞`, if `r > 0`. -/
theorem linear_quotient (p q r s : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => (p * k + q) / (r * k + s)) atTop (𝓝 (p / r)) := by
  have h1 : Tendsto (fun k : ℕ => (p + q / k) / (r + s / k)) atTop (𝓝 ((p + 0) / (r + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat q)).div
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat s)) (by simpa using hr.ne')
  rw [add_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← mul_div_mul_right _ _ hk]
  congr 1 <;> field_simp

/-- Drill `dev.ana.exchange.limits.syrup-and-water/both-orders`. For `(2m + n)/(m + n)` the limit is `1` if
first `n → ∞` and then `m → ∞`, and `2` in the other order. For `3mn/(mn + m + n)` it is `3` in both
orders. The inner limits are those of the explanation: `1` and `2` in the first table, for every fixed
`m` or `n`, and `3m/(m + 1)` and `3n/(n + 1)` in the second. -/
theorem both_orders :
    (∀ L, InnerThenOuter (fun m n => (2 * m + n) / (m + n)) L ↔ L = 1) ∧
    (∀ L, InnerThenOuter (fun n m => (2 * m + n) / (m + n)) L ↔ L = 2) ∧
    (∀ L, InnerThenOuter (fun m n => 3 * m * n / (m * n + m + n)) L ↔ L = 3) ∧
    (∀ L, InnerThenOuter (fun n m => 3 * m * n / (m * n + m + n)) L ↔ L = 3) ∧
    (∀ m : ℕ, Tendsto (fun n : ℕ => (2 * m + n : ℝ) / (m + n)) atTop (𝓝 1)) ∧
    (∀ n : ℕ, Tendsto (fun m : ℕ => (2 * m + n : ℝ) / (m + n)) atTop (𝓝 2)) ∧
    (∀ m : ℕ, Tendsto (fun n : ℕ => (3 * m * n : ℝ) / (m * n + m + n)) atTop
      (𝓝 (3 * m / (m + 1)))) ∧
    (∀ n : ℕ, Tendsto (fun m : ℕ => (3 * m * n : ℝ) / (m * n + m + n)) atTop
      (𝓝 (3 * n / (n + 1)))) ∧
    Tendsto (fun k : ℕ => (3 * k : ℝ) / (k + 1)) atTop (𝓝 3) := by
  have h1 : ∀ m : ℕ, Tendsto (fun n : ℕ => (2 * m + n : ℝ) / (m + n)) atTop (𝓝 1) := fun m => by
    have := linear_quotient 1 (2 * m) 1 m one_pos
    rw [div_one] at this
    exact this.congr fun n => by congr 1 <;> ring
  have h2 : ∀ n : ℕ, Tendsto (fun m : ℕ => (2 * m + n : ℝ) / (m + n)) atTop (𝓝 2) := fun n => by
    have := linear_quotient 2 n 1 n one_pos
    rw [div_one] at this
    exact this.congr fun m => by congr 1; ring
  have h3 : ∀ m : ℕ, Tendsto (fun n : ℕ => (3 * m * n : ℝ) / (m * n + m + n)) atTop
      (𝓝 (3 * m / (m + 1))) := fun m =>
    (linear_quotient (3 * m) 0 (m + 1) m (by positivity)).congr fun n => by congr 1 <;> ring
  have h4 : ∀ n : ℕ, Tendsto (fun m : ℕ => (3 * m * n : ℝ) / (m * n + m + n)) atTop
      (𝓝 (3 * n / (n + 1))) := fun n =>
    (linear_quotient (3 * n) 0 (n + 1) n (by positivity)).congr fun m => by congr 1 <;> ring
  have h5 : Tendsto (fun k : ℕ => (3 * k : ℝ) / (k + 1)) atTop (𝓝 3) := by
    have := linear_quotient 3 0 1 1 one_pos
    rw [div_one] at this
    exact this.congr fun k => by congr 1 <;> ring
  exact ⟨InnerThenOuter.iff ⟨_, fun m _ => h1 m, tendsto_const_nhds⟩,
    InnerThenOuter.iff ⟨_, fun n _ => h2 n, tendsto_const_nhds⟩,
    InnerThenOuter.iff ⟨_, fun m _ => h3 m, h5⟩, InnerThenOuter.iff ⟨_, fun n _ => h4 n, h5⟩,
    h1, h2, h3, h4, h5⟩

/-- The share of syrup, in per cent, if there are `m` parts of syrup and `n` parts of water. -/
noncomputable def percent (m n : ℕ) : ℝ := 100 * ((m : ℝ) / (m + n))

/-- Drill `dev.ana.exchange.limits.syrup-and-water/along-a-way`. With `n = 4m`, `n = m + 100`, `n = m²` and
`m = n²` the share tends to `20`, `50`, `0` and `100` per cent. The shares are `1/5`, `m/(2m + 100)`,
`1/(1 + m)` and `n/(n + 1)`. -/
theorem along_a_way :
    Tendsto (fun m => percent m (4 * m)) atTop (𝓝 20) ∧
    Tendsto (fun m => percent m (m + 100)) atTop (𝓝 50) ∧
    Tendsto (fun m => percent m (m ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => percent (n ^ 2) n) atTop (𝓝 100) ∧
    ∀ k : ℕ, 1 ≤ k → percent k (4 * k) = 100 * (1 / 5) ∧
      percent k (k + 100) = 100 * (k / (2 * k + 100)) ∧
      percent k (k ^ 2) = 100 * (1 / (1 + k)) ∧ percent (k ^ 2) k = 100 * (k / (k + 1)) := by
  have e : ∀ k : ℕ, 1 ≤ k → percent k (4 * k) = 100 * (1 / 5) ∧
      percent k (k + 100) = 100 * (k / (2 * k + 100)) ∧
      percent k (k ^ 2) = 100 * (1 / (1 + k)) ∧ percent (k ^ 2) k = 100 * (k / (k + 1)) := by
    intro k hk
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    unfold percent
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have ev := eventually_ge_atTop (α := ℕ) 1
  refine ⟨?_, ?_, ?_, ?_, e⟩
  · refine (tendsto_const_nhds (x := (20 : ℝ))).congr' ?_
    filter_upwards [ev] with k hk
    rw [(e k hk).1]; norm_num
  · have h := (linear_quotient 1 0 2 100 two_pos).const_mul 100
    rw [show (100 : ℝ) * (1 / 2) = 50 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [ev] with k hk
    rw [(e k hk).2.1, one_mul, add_zero]
  · have h := (linear_quotient 0 1 1 1 one_pos).const_mul 100
    rw [show (100 : ℝ) * (0 / 1) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [ev] with k hk
    rw [(e k hk).2.2.1, zero_mul, zero_add, one_mul, add_comm (k : ℝ)]
  · have h := (linear_quotient 1 0 1 1 one_pos).const_mul 100
    rw [show (100 : ℝ) * (1 / 1) = 100 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [ev] with k hk
    rw [(e k hk).2.2.2, one_mul, add_zero]

/-! ### At one pace -/

/-- If `x ^ k` is not below `1/10` and `x ^ (k + 1)` is, then `x ^ n < 1/10` holds exactly from `k + 1`
on. -/
theorem from_which {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {k : ℕ} (hk : 1 / 10 ≤ x ^ k)
    (hk' : x ^ (k + 1) < 1 / 10) (n : ℕ) : x ^ n < 1 / 10 ↔ k + 1 ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact absurd (hk.trans (pow_le_pow_of_le_one h0 h1 (by omega : n ≤ k))) h.not_ge
  · exact fun hn => (pow_le_pow_of_le_one h0 h1 hn).trans_lt hk'

/-- For every `n` there is a point `x < 1` such that `xⁿ ≥ 1/10` for all points between it and `1`. -/
theorem near_one (n : ℕ) : ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ x, p < x → x < 1 → 1 / 10 ≤ x ^ n := by
  have c : Tendsto (fun x : ℝ => x ^ n) (𝓝 1) (𝓝 (1 ^ n)) := (continuous_pow n).tendsto 1
  rw [one_pow] at c
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (c.eventually (lt_mem_nhds
    (show (1 / 10 : ℝ) < 1 by norm_num)))
  refine ⟨max 0 (1 - δ), le_max_left _ _, max_lt one_pos (by linarith), fun x hx hx1 => (h ?_).le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [le_max_right 0 (1 - δ)]

/-- Drill `dev.ana.exchange.limits.syrup-and-water/how-late`. `xⁿ < 1/10` holds exactly from `4` on for
`x = 0.5`, from `11` on for `x = 0.8`, and from `230` on for `x = 0.99`. The powers named in the
explanation are right to the digits given. For every `0 ≤ x < 1` the powers go to `0`. A point closer to
`1` never waits less, close to `1` one waits longer than any given `n`, and no `n` will do for all
`x`. -/
theorem how_late :
    (∀ n : ℕ, (0.5 : ℝ) ^ n < 1 / 10 ↔ 4 ≤ n) ∧
    (∀ n : ℕ, (0.8 : ℝ) ^ n < 1 / 10 ↔ 11 ≤ n) ∧
    (∀ n : ℕ, (0.99 : ℝ) ^ n < 1 / 10 ↔ 230 ≤ n) ∧
    ((1 / 2 : ℝ) ^ 3 = 0.125 ∧ (1 / 2 : ℝ) ^ 4 = 0.0625 ∧
      |(0.8 : ℝ) ^ 10 - 0.107| < 0.0005 ∧ |(0.8 : ℝ) ^ 11 - 0.086| < 0.0005 ∧
      |(0.99 : ℝ) ^ 229 - 0.1001| < 0.00005 ∧ |(0.99 : ℝ) ^ 230 - 0.0991| < 0.00005) ∧
    (∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) ∧
    (∀ (x y : ℝ) (n : ℕ), 0 ≤ x → x ≤ y → y ^ n < 1 / 10 → x ^ n < 1 / 10) ∧
    (∀ N : ℕ, ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ x, p < x → x < 1 → ∀ n ≤ N, 1 / 10 ≤ x ^ n) ∧
    ¬ ∃ n : ℕ, ∀ x : ℝ, 0 ≤ x → x < 1 → x ^ n < 1 / 10 := by
  refine ⟨from_which (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    from_which (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    from_which (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨by norm_num, by norm_num, by norm_num [abs_lt], by norm_num [abs_lt], by norm_num [abs_lt],
      by norm_num [abs_lt]⟩,
    fun x h0 h1 => tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1,
    fun x y n h0 h h' => (pow_le_pow_left₀ h0 h n).trans_lt h', fun N => ?_, ?_⟩
  · obtain ⟨p, h0, h1, h⟩ := near_one N
    exact ⟨p, h0, h1, fun x hx hx1 n hn => (h x hx hx1).trans
      (pow_le_pow_of_le_one (h0.trans hx.le) hx1.le hn)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨p, h0, h1, h⟩ := near_one n
    have := h ((p + 1) / 2) (by linarith) (by linarith)
    linarith [hn ((p + 1) / 2) (by linarith) (by linarith)]

/-- `(n/(n + 1))^(n + 1) ≥ 1/4` for `n ≥ 1`, by the inequality of Bernoulli for the exponent
`(n + 1)/2`. -/
theorem quarter_le (n : ℕ) (hn : 1 ≤ n) : 1 / 4 ≤ ((n : ℝ) / (n + 1)) ^ (n + 1) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0 : ℝ) < n + 1 := by linarith
  have q0 : (0 : ℝ) ≤ n / (n + 1) := by positivity
  have b := one_add_mul_self_le_rpow_one_add (s := -(1 / ((n : ℝ) + 1))) (p := ((n : ℝ) + 1) / 2)
    (by rw [neg_le_neg_iff, div_le_one pos]; linarith) (by linarith)
  rw [show 1 + ((n : ℝ) + 1) / 2 * -(1 / ((n : ℝ) + 1)) = 1 / 2 by field_simp; ring,
    show 1 + -(1 / ((n : ℝ) + 1)) = n / (n + 1) by field_simp; ring] at b
  have e : (((n : ℝ) / (n + 1)) ^ (((n : ℝ) + 1) / 2)) ^ 2 = (n / (n + 1)) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [← e]
  nlinarith

/-- For `0 ≤ x ≤ 1` the value `n xⁿ (1 - x)` is at most the value at `x = n/(n + 1)`. -/
theorem le_at_worst (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (h0 : 0 ≤ x) :
    n * x ^ n * (1 - x) ≤ ((n : ℝ) / (n + 1)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases h0.eq_or_lt with rfl | hx
  · rw [zero_pow (by omega)]; simp; positivity
  -- with `x = y n/(n + 1)` the claim is `yⁿ (1 + n (1 - y)) ≤ 1`
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = y * (n / (n + 1)) :=
    ⟨x * ((n + 1) / n), by positivity, by field_simp⟩
  have key : y ^ n * (1 + n * (1 - y)) ≤ 1 := by
    have b := one_add_mul_le_pow (a := y⁻¹ - 1) (by have := inv_pos.2 hy; linarith) n
    rw [add_sub_cancel, inv_pow] at b
    have c : 1 - y ≤ y⁻¹ - 1 := by
      have : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
      have := inv_pos.2 hy
      nlinarith [mul_nonneg this.le (sq_nonneg (y - 1))]
    have yn : 0 < y ^ n := by positivity
    calc y ^ n * (1 + n * (1 - y)) ≤ y ^ n * (y ^ n)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ b) yn.le
          have := mul_le_mul_of_nonneg_left c hn'.le
          linarith
      _ = 1 := mul_inv_cancel₀ yn.ne'
  have e : n * (y * ((n : ℝ) / (n + 1))) ^ n * (1 - y * (n / (n + 1))) =
      (n / (n + 1)) ^ (n + 1) * (y ^ n * (1 + n * (1 - y))) := by
    rw [mul_pow, pow_succ]; field_simp; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) key

/-- If functions have at some points of `S`, for each `n ≥ 1`, a value of at least `c > 0`, they do not
converge to `0` uniformly on `S`. -/
theorem not_uniform {f : ℕ → ℝ → ℝ} {S : Set ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ n ≥ 1, ∃ x ∈ S, c ≤ f n x) : ¬ TendstoUniformlyOn f (fun _ => 0) atTop S := by
  intro H
  obtain ⟨n, h1, hn⟩ := ((eventually_ge_atTop 1).and (Metric.tendstoUniformlyOn_iff.1 H c hc)).exists
  obtain ⟨x, hx, hcx⟩ := h n h1
  have := hn x hx
  rw [Real.dist_eq, zero_sub, abs_neg] at this
  exact absurd (hcx.trans (le_abs_self _)) this.not_ge

/-- If the values on `S` are at most `1/n` in absolute value for `n ≥ 1`, the functions converge to `0`
uniformly on `S`. -/
theorem uniform_of_le {f : ℕ → ℝ → ℝ} {S : Set ℝ} (h : ∀ n ≥ 1, ∀ x ∈ S, |f n x| ≤ 1 / n) :
    TendstoUniformlyOn f (fun _ => 0) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)] with n h1 hn x hx
  rw [Real.dist_eq, zero_sub, abs_neg]
  exact (h n h1 x hx).trans_lt hn

/-- Drill `dev.ana.exchange.limits.syrup-and-water/which-uniform`. On `0 ≤ x ≤ 1` all four sequences go to
`0` at every point. `x/n` and `sin(nx)/n` do so uniformly, `nx/(1 + n²x²)` and `n xⁿ (1 - x)` do not. The
values of the first two are at most `1/n` in absolute value. The third has the value `1/2` at `x = 1/n`.
The fourth has its largest value at `x = n/(n + 1)`, which is `(n/(n + 1))^(n + 1) ≥ 1/4`. The
points `1/n` go to `0`, and the points `n/(n + 1)` go to `1`. -/
theorem which_uniform :
    ((∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => x / n) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => Real.sin (n * x) / n) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => n * x / (1 + n ^ 2 * x ^ 2)) atTop (𝓝 0)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => n * x ^ n * (1 - x)) atTop (𝓝 0)) ∧
    (TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x / n) (fun _ => 0) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.sin (n * x) / n) (fun _ => 0) atTop
        (Icc 0 1) ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => n * x / (1 + n ^ 2 * x ^ 2)) (fun _ => 0) atTop
        (Icc 0 1) ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => n * x ^ n * (1 - x)) (fun _ => 0) atTop
        (Icc 0 1)) ∧
    (Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ x ∈ Icc (0 : ℝ) 1, |x / n| ≤ 1 / n ∧ |Real.sin (n * x) / n| ≤ 1 / n) ∧
      ((n : ℝ) * (1 / n) / (1 + n ^ 2 * (1 / n) ^ 2) = 1 / 2) ∧
      ((n : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 ∧
        (∀ x ∈ Icc (0 : ℝ) 1, n * x ^ n * (1 - x) ≤
          n * ((n : ℝ) / (n + 1)) ^ n * (1 - n / (n + 1))) ∧
        n * ((n : ℝ) / (n + 1)) ^ n * (1 - n / (n + 1)) = ((n : ℝ) / (n + 1)) ^ (n + 1) ∧
        1 / 4 ≤ ((n : ℝ) / (n + 1)) ^ (n + 1)) := by
  have facts : ∀ n : ℕ, 1 ≤ n →
      (∀ x ∈ Icc (0 : ℝ) 1, |x / n| ≤ 1 / n ∧ |Real.sin (n * x) / n| ≤ 1 / n) ∧
      ((n : ℝ) * (1 / n) / (1 + n ^ 2 * (1 / n) ^ 2) = 1 / 2) ∧
      ((n : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 ∧
        (∀ x ∈ Icc (0 : ℝ) 1, n * x ^ n * (1 - x) ≤
          n * ((n : ℝ) / (n + 1)) ^ n * (1 - n / (n + 1))) ∧
        n * ((n : ℝ) / (n + 1)) ^ n * (1 - n / (n + 1)) = ((n : ℝ) / (n + 1)) ^ (n + 1) ∧
        1 / 4 ≤ ((n : ℝ) / (n + 1)) ^ (n + 1)) := by
    intro n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have e : n * ((n : ℝ) / (n + 1)) ^ n * (1 - n / (n + 1)) = ((n : ℝ) / (n + 1)) ^ (n + 1) := by
      rw [pow_succ]; field_simp; ring
    refine ⟨fun x hx => ⟨?_, ?_⟩, by field_simp; norm_num,
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩, fun x hx => ?_, e,
      quarter_le n hn⟩
    · rw [abs_div, abs_of_pos pos, abs_of_nonneg hx.1]
      exact div_le_div_of_nonneg_right hx.2 pos.le
    · rw [abs_div, abs_of_pos pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) pos.le
    · rw [e]; exact le_at_worst n hn x hx.1
  have u1 : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x / n) (fun _ => 0) atTop (Icc 0 1) :=
    uniform_of_le fun n hn x hx => ((facts n hn).1 x hx).1
  have u2 : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.sin (n * x) / n) (fun _ => 0) atTop
      (Icc 0 1) := uniform_of_le fun n hn x hx => ((facts n hn).1 x hx).2
  refine ⟨⟨fun x hx => u1.tendsto_at hx, fun x hx => u2.tendsto_at hx, fun x hx => ?_,
    fun x hx => ?_⟩, ⟨u1, u2, ?_, ?_⟩,
    ⟨tendsto_const_div_atTop_nhds_zero_nat 1, by simpa using linear_quotient 1 0 1 1 one_pos⟩, facts⟩
  · rcases hx.1.eq_or_lt with rfl | hx0
    · simp
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1 / x))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rcases hx.2.eq_or_lt with rfl | hx1
    · simp
    · simpa using (tendsto_self_mul_const_pow_of_lt_one hx.1 hx1).mul_const (1 - x)
  · refine not_uniform (c := 1 / 2) (by norm_num) fun n hn => ⟨1 / n, ⟨by positivity, ?_⟩,
      (facts n hn).2.1.ge⟩
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hn
  · refine not_uniform (c := 1 / 4) (by norm_num) fun n hn => ⟨n / (n + 1), (facts n hn).2.2.1, ?_⟩
    have := (facts n hn).2.2.2
    exact this.2.2.trans this.2.1.ge

/-! ### Who chooses first? -/

/-- The limit of the powers `xⁿ` on `0 ≤ x ≤ 1`: it is `1` at the point `1` and `0` elsewhere. -/
noncomputable def jump (x : Icc (0 : ℝ) 1) : ℝ := if x = 1 then 1 else 0

/-- Drill `dev.ana.exchange.limits.syrup-and-water/who-first`. The order "first `n`, then `δ`, then `x`"
proves the theorem, for all metric spaces: one `n` serves for all points, then one `δ` serves for this map
`fₙ`, and every `x` closer than `δ` to `a` has `f x` close to `f a`. What a merely pointwise limit allows is shown with
the continuous functions `xⁿ` on `0 ≤ x ≤ 1` and `a = 1`. There each point `x` has its own good `n`, and this
`n` its own `δ`, and yet the limit is not continuous at `a`. And at the error `1/2` no `δ` that is chosen before `n` serves
for all these maps, not even for all from some place on. (This does not say that a uniform limit has no other proof.) -/
theorem who_first :
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : ℕ → X → Y) (g : X → Y) (a : X),
      TendstoUniformly f g atTop → (∀ n, ContinuousAt (f n) a) →
      (∀ ε > 0, ∃ n, (∀ s, dist (f n s) (g s) < ε) ∧
        ∃ δ > 0, (∀ x, dist x a < δ → dist (f n x) (f n a) < ε) ∧
          ∀ x, dist x a < δ → dist (g x) (g a) < 3 * ε) ∧
      ContinuousAt g a) ∧
    ((∀ n : ℕ, Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) ∧
      (∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 (jump x))) ∧
      (∀ ε > 0, ∀ x : Icc (0 : ℝ) 1, ∃ n : ℕ, |(x : ℝ) ^ n - jump x| < ε ∧
        |((1 : Icc (0 : ℝ) 1) : ℝ) ^ n - jump 1| < ε ∧
        ∃ δ > 0, ∀ y : Icc (0 : ℝ) 1, dist y 1 < δ → |(y : ℝ) ^ n - 1| < ε) ∧
      ¬ ContinuousAt jump 1) ∧
    ∀ δ > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ x : Icc (0 : ℝ) 1, dist x 1 < δ ∧ 1 / 2 ≤ |(x : ℝ) ^ n - 1| := by
  have cont : ∀ n : ℕ, Continuous fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n := fun n => by fun_prop
  have lim : ∀ x : Icc (0 : ℝ) 1, Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 (jump x)) := by
    intro x
    by_cases h : x = 1
    · subst h; simp [jump]
    · rw [jump, ite_eq_right h]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one x.2.1
        (lt_of_le_of_ne x.2.2 fun e => h (Subtype.ext e))
  -- close to `1` there are points other than `1`
  have near : ∀ δ > 0, ∃ x : Icc (0 : ℝ) 1, dist x 1 < δ ∧ x ≠ 1 := by
    intro δ hδ
    have m1 : 0 < min δ 1 := lt_min hδ one_pos
    have m2 := min_le_left δ 1
    have m3 := min_le_right δ 1
    refine ⟨⟨1 - min δ 1 / 2, by linarith, by linarith⟩, ?_, fun e => ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp <;> linarith
    · have : 1 - min δ 1 / 2 = 1 := congrArg Subtype.val e
      linarith
  refine ⟨?_, ⟨cont, lim, ?_, ?_⟩, ?_⟩
  · intro X Y _ _ f g a hu hc
    have steps : ∀ ε > 0, ∃ n, (∀ s, dist (f n s) (g s) < ε) ∧
        ∃ δ > 0, (∀ x, dist x a < δ → dist (f n x) (f n a) < ε) ∧
          ∀ x, dist x a < δ → dist (g x) (g a) < 3 * ε := by
      intro ε hε
      obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hu ε hε).exists
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc n) ε hε
      refine ⟨n, fun s => by rw [dist_comm]; exact hn s, δ, hδ, fun x hx => h hx, fun x hx => ?_⟩
      have t := dist_triangle4 (g x) (f n x) (f n a) (g a)
      have h1 := hn x
      have h2 := hn a
      rw [dist_comm] at h2
      linarith [h hx]
    refine ⟨steps, Metric.continuousAt_iff.2 fun ε hε => ?_⟩
    obtain ⟨n, -, δ, hδ, -, h⟩ := steps (ε / 3) (by linarith)
    exact ⟨δ, hδ, fun {x} hx => by linarith [h x hx]⟩
  · intro ε hε x
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 (lim x) ε hε).exists
    refine ⟨n, by rwa [Real.dist_eq] at hn, by simpa [jump] using hε, ?_⟩
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1
      (show ContinuousAt _ (1 : Icc (0 : ℝ) 1) from (cont n).continuousAt) ε hε
    exact ⟨δ, hδ, fun y hy => by simpa [Real.dist_eq] using h hy⟩
  · intro h
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h 1 one_pos
    obtain ⟨x, hx, hne⟩ := near δ hδ
    have := h hx
    simp [jump, hne] at this
  · intro δ hδ N
    obtain ⟨x, hx, hne⟩ := near δ hδ
    have l := lim x
    rw [jump, ite_eq_right hne] at l
    obtain ⟨n, hn, hN⟩ := ((l.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
      (eventually_ge_atTop N)).exists
    refine ⟨n, hN, x, hx, ?_⟩
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

open Classical in
/-- The function which is `1/n` at the fractions and `0` at all other points. -/
noncomputable def dust (n : ℕ) (x : ℝ) : ℝ := if Irrational x then 0 else 1 / n

/-- Drill `dev.ana.exchange.limits.syrup-and-water/better-limit`. Yes: there are functions on the real line
none of which is continuous at any point, which converge uniformly to a function that is continuous
everywhere. The example of the explanation is one: the function that is `1/n` at the fractions and `0`
elsewhere takes both values in every ball around every point, two of its values differ by at most `1/n`, and the
uniform limit is `0`. In the other direction, a uniform limit of continuous functions is always
continuous. -/
theorem better_limit :
    (∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), TendstoUniformly f g atTop ∧
      (∀ n x, ¬ ContinuousAt (f n) x) ∧ Continuous g) ∧
    ((∀ n ≥ 1, ∀ x, ¬ ContinuousAt (dust n) x) ∧
      (∀ n, ∀ x, ∀ r > 0, (∃ y, |y - x| < r ∧ dust n y = 1 / n) ∧ ∃ y, |y - x| < r ∧ dust n y = 0) ∧
      (∀ n x y, |dust n x - dust n y| ≤ 1 / n) ∧
      TendstoUniformly dust (fun _ => 0) atTop) ∧
    ∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (f : ℕ → X → Y) (g : X → Y),
      TendstoUniformly f g atTop → (∀ n, Continuous (f n)) → Continuous g := by
  have both : ∀ n, ∀ x, ∀ r > 0,
      (∃ y, |y - x| < r ∧ dust n y = 1 / n) ∧ ∃ y, |y - x| < r ∧ dust n y = 0 := by
    intro n x r hr
    constructor
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x < x + r by linarith)
      exact ⟨q, by rw [abs_lt]; constructor <;> linarith, by simp [dust]⟩
    · obtain ⟨y, hy, h1, h2⟩ := exists_irrational_btwn (show x < x + r by linarith)
      exact ⟨y, by rw [abs_lt]; constructor <;> linarith, by simp [dust, hy]⟩
  have val : ∀ n x, 0 ≤ dust n x ∧ dust n x ≤ 1 / n := by
    intro n x
    unfold dust
    split_ifs <;> simp
  have nowhere : ∀ n ≥ 1, ∀ x, ¬ ContinuousAt (dust n) x := by
    intro n hn x h
    have pos : (0 : ℝ) < 1 / n := one_div_pos.2 (by exact_mod_cast hn)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h (1 / n / 2) (by linarith)
    obtain ⟨⟨y, hy, ey⟩, z, hz, ez⟩ := both n x δ hδ
    have a := h (x := y) (by rwa [Real.dist_eq])
    have b := h (x := z) (by rwa [Real.dist_eq])
    rw [ey, Real.dist_eq, abs_lt] at a
    rw [ez, Real.dist_eq, abs_lt] at b
    linarith [a.2, b.1]
  have unif : TendstoUniformly dust (fun _ => 0) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact uniform_of_le fun n _ x _ => by rw [abs_of_nonneg (val n x).1]; exact (val n x).2
  refine ⟨⟨fun n => dust (n + 1), _, fun u hu => (tendsto_add_atTop_nat 1).eventually (unif u hu),
    fun n => nowhere _ (by omega), continuous_const⟩, ⟨nowhere, both, fun n x y => ?_, unif⟩,
    fun X Y _ _ f g h hc => h.continuous (Frequently.of_forall hc)⟩
  rw [abs_le]
  constructor <;> linarith [(val n x).1, (val n x).2, (val n y).1, (val n y).2]

/-! ### What passes to the limit? -/

/-- Drill `dev.ana.exchange.limits.syrup-and-water/slope-and-area`. For `fₙ(x) = xⁿ/n` on `0 ≤ x ≤ 1` the
largest value and the area go to `0` and the slope at `1` goes to `1`. The largest value is `1/n`, the
convergence to `0` is uniform, the area is `1/(n(n + 1))` and is not larger than the largest value, and the
slope at `x` is `xⁿ⁻¹`, which is `1` at `x = 1`. The limit function `0` has the slope `0` there. Slopes at the
ends are one-sided, within the interval. -/
theorem slope_and_area :
    (Tendsto (fun n : ℕ => sSup ((fun x : ℝ => x ^ n / n) '' Icc 0 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, x ^ n / n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => derivWithin (fun x : ℝ => x ^ n / n) (Icc 0 1) 1) atTop (𝓝 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      IsGreatest ((fun x : ℝ => x ^ n / n) '' Icc 0 1) (1 / n) ∧
      ∫ x in (0 : ℝ)..1, x ^ n / n = 1 / (n * (n + 1)) ∧
      (1 : ℝ) / (n * (n + 1)) ≤ 1 / n ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ n / n) (x ^ (n - 1)) (Icc 0 1) x) ∧
      derivWithin (fun x : ℝ => x ^ n / n) (Icc 0 1) 1 = 1) ∧
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n / n) (fun _ => 0) atTop (Icc 0 1) ∧
    derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) 1 = 0 := by
  have facts : ∀ n : ℕ, 1 ≤ n →
      IsGreatest ((fun x : ℝ => x ^ n / n) '' Icc 0 1) (1 / n) ∧
      ∫ x in (0 : ℝ)..1, x ^ n / n = 1 / (n * (n + 1)) ∧
      (1 : ℝ) / (n * (n + 1)) ≤ 1 / n ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ n / n) (x ^ (n - 1)) (Icc 0 1) x) ∧
      derivWithin (fun x : ℝ => x ^ n / n) (Icc 0 1) 1 = 1 := by
    intro n hn
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    have der : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ => x ^ n / n) (x ^ (n - 1)) (Icc 0 1) x := fun x _ => by
      have := ((hasDerivAt_pow n x).div_const (n : ℝ)).hasDerivWithinAt (s := Icc 0 1)
      rwa [mul_div_cancel_left₀ _ pos.ne'] at this
    refine ⟨⟨⟨1, by simp, by simp⟩, ?_⟩, ?_, ?_, der, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact div_le_div_of_nonneg_right (pow_le_one₀ hx.1 hx.2) pos.le
    · rw [intervalIntegral.integral_div, integral_pow]
      simp
      field_simp
    · exact one_div_le_one_div_of_le pos (by nlinarith)
    · rw [(der 1 (by simp)).derivWithin (uniqueDiffOn_Icc one_pos 1 (by simp)), one_pow]
  have z := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have ev := eventually_ge_atTop (α := ℕ) 1
  refine ⟨⟨z.congr' ?_, squeeze_zero' ?_ ?_ z, tendsto_const_nhds.congr' ?_⟩, facts,
    uniform_of_le fun n hn x hx => ?_, by simp⟩
  · filter_upwards [ev] with n hn using (facts n hn).1.csSup_eq.symm
  · filter_upwards [ev] with n hn
    rw [(facts n hn).2.1]; positivity
  · filter_upwards [ev] with n hn
    rw [(facts n hn).2.1]; exact (facts n hn).2.2.1
  · filter_upwards [ev] with n hn using (facts n hn).2.2.2.2.symm
  · have := hx.1
    rw [abs_of_nonneg (by positivity)]
    exact (facts n hn).1.2 ⟨x, hx, rfl⟩

/-- `L` is the value of the table `a` at the corner: the entries are as close to `L` as we like as soon as
`m` and `n` are both large enough. -/
def CornerValue (a : ℕ → ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, |a m n - L| < ε

/-- Whoever goes to the corner along any way, with both numbers growing, comes to its value. -/
theorem CornerValue.along {a : ℕ → ℕ → ℝ} {L : ℝ} (h : CornerValue a L) {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    Tendsto (fun k => a (u k) (v k)) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := h ε hε
  filter_upwards [hu.eventually_ge_atTop K, hv.eventually_ge_atTop K] with k h1 h2
  exact hK _ h1 _ h2

/-- If the entries lie between `0` and `2/K` as soon as `m, n ≥ K`, the value at the corner is `0`, and no
other number is. -/
theorem corner_zero {a : ℕ → ℕ → ℝ}
    (h : ∀ K ≥ 1, ∀ m ≥ K, ∀ n ≥ K, 0 ≤ a m n ∧ a m n ≤ 2 / (K : ℝ)) (L : ℝ) :
    CornerValue a L ↔ L = 0 := by
  have h0 : CornerValue a 0 := by
    intro ε hε
    obtain ⟨K, hK, h1⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually
      (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [sub_zero, abs_of_nonneg (h K h1 m hm n hn).1]
    exact (h K h1 m hm n hn).2.trans_lt hK
  exact ⟨fun h' => tendsto_nhds_unique (h'.along tendsto_id tendsto_id)
    (h0.along tendsto_id tendsto_id), fun e => e ▸ h0⟩

/-- Drill `dev.ana.exchange.limits.syrup-and-water/which-corner`. The tables `1/(m + n)` and `(m + n)/(mn)`
have the value `0` at the corner and no other. The tables `m/(m + 2n)` and "`1` if `m = n`, and `0`
otherwise" have none. The reasons are those of the explanation: the bounds `1/(2K)` and `2/K` for
`m, n ≥ K`, the entries `1/3` and `1/5` for `n = m` and `n = 2m`, and the diagonal. The limits of the
table with `1` on the diagonal are `0` in both orders. -/
theorem which_corner :
    ((∀ L, CornerValue (fun m n => 1 / (m + n)) L ↔ L = 0) ∧
      (¬ ∃ L, CornerValue (fun m n => m / (m + 2 * n)) L) ∧
      (¬ ∃ L, CornerValue (fun m n => if m = n then 1 else 0) L) ∧
      ∀ L, CornerValue (fun m n => (m + n) / (m * n)) L ↔ L = 0) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ m ≥ K, ∀ n ≥ K, 1 / ((m : ℝ) + n) ≤ 1 / (2 * K) ∧
      ((m : ℝ) + n) / (m * n) = 1 / m + 1 / n ∧ 1 / (m : ℝ) + 1 / n ≤ 2 / K) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) / (m + 2 * m) = 1 / 3 ∧ (m : ℝ) / (m + 2 * (2 * m : ℕ)) = 1 / 5) ∧
    (InnerThenOuter (fun m n => if m = n then 1 else 0) 0 ∧
      InnerThenOuter (fun n m => if m = n then 1 else 0) 0) := by
  have bounds : ∀ K : ℕ, 1 ≤ K → ∀ m ≥ K, ∀ n ≥ K, 1 / ((m : ℝ) + n) ≤ 1 / (2 * K) ∧
      ((m : ℝ) + n) / (m * n) = 1 / m + 1 / n ∧ 1 / (m : ℝ) + 1 / n ≤ 2 / K := by
    intro K hK m hm n hn
    have k0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hm : (K : ℝ) ≤ m := by exact_mod_cast hm
    have hn : (K : ℝ) ≤ n := by exact_mod_cast hn
    have m0 := k0.trans_le hm
    have n0 := k0.trans_le hn
    refine ⟨one_div_le_one_div_of_le (by positivity) (by linarith), by field_simp; ring, ?_⟩
    have h1 := one_div_le_one_div_of_le k0 hm
    have h2 := one_div_le_one_div_of_le k0 hn
    rw [show (2 : ℝ) / K = 1 / K + 1 / K by ring]
    linarith
  have ways : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) / (m + 2 * m) = 1 / 3 ∧ (m : ℝ) / (m + 2 * (2 * m : ℕ)) = 1 / 5 := by
    intro m hm
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast
    constructor <;> field_simp <;> ring
  have dbl : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 2 * m by omega) tendsto_id
  have ev := eventually_ge_atTop (α := ℕ) 1
  refine ⟨⟨corner_zero fun K hK m hm n hn => ⟨by positivity, ?_⟩, ?_, ?_,
    corner_zero fun K hK m hm n hn => ⟨by positivity, ?_⟩⟩, bounds, ways, ?_, ?_⟩
  · refine (bounds K hK m hm n hn).1.trans ?_
    have k0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_le_div_iff₀ (by positivity) k0]
    linarith
  · rintro ⟨L, h⟩
    have h1 := tendsto_nhds_unique (h.along tendsto_id tendsto_id)
      ((tendsto_const_nhds (x := (1 / 3 : ℝ))).congr' (by
        filter_upwards [ev] with m hm using (ways m hm).1.symm))
    have h2 := tendsto_nhds_unique (h.along tendsto_id dbl)
      ((tendsto_const_nhds (x := (1 / 5 : ℝ))).congr' (by
        filter_upwards [ev] with m hm using (ways m hm).2.symm))
    norm_num [h1] at h2
  · rintro ⟨L, h⟩
    have h1 := tendsto_nhds_unique (h.along tendsto_id tendsto_id)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun m => by simp)
    have h2 := tendsto_nhds_unique (h.along tendsto_id dbl)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr' (by
        filter_upwards [ev] with m hm
        rw [ite_eq_right]
        change m ≠ 2 * m
        omega))
    norm_num [h1] at h2
  · have := (bounds K hK m hm n hn).2
    rw [this.1]
    exact this.2
  · refine ⟨fun _ => 0, fun m _ => tendsto_const_nhds.congr' ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop m] with n hn
    rw [ite_eq_right (by omega)]
  · refine ⟨fun _ => 0, fun n _ => tendsto_const_nhds.congr' ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [ite_eq_right (by omega)]

end Arche.Drills.Items.SyrupAndWater
