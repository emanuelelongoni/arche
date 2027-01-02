import Arche.Lessons.First.W5Exchange.Limits
import Arche.Lessons.First.W5Exchange.Majorant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Taking a limit inside an infinite sum

Certificates for `ana.exchange.termwise-limit.proof` and `ana.exchange.eg-exponential`. The number
of the row is read as the point `1/(n+1)` of the set `D = {1, 1/2, 1/3, …}`, which approaches `0`;
then the theorem on the exchange of two limits applies. Rows and columns are numbered from `0`.
Mathlib's theorem of Tannery is not used.
-/

namespace Arche.Lessons.First.W5Exchange.Termwise

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange.Shared
open Arche.Lessons.First.W5Exchange.Limits

variable {V : Type*} [NormedAddCommGroup V] {a : ℕ → ℕ → V} {l : ℕ → V} {M : ℕ → ℝ} {T : ℝ}

/-- The `k`-th term as a map on `D = {1, 1/2, 1/3, …}`: its value at `1/(n+1)` is `a n k`. -/
noncomputable def term (a : ℕ → ℕ → V) (k : ℕ) (x : reciprocals) : V := a (index.symm x) k

omit [NormedAddCommGroup V] in
theorem term_point (a : ℕ → ℕ → V) (k n : ℕ) : term a k (point n) = a n k :=
  congrArg (fun m => a m k) (index.symm_apply_apply n)

/-- Step 1. The partial sums `s_N` converge uniformly on `D`, by the majorant criterion. -/
theorem partial_uniformly [CompleteSpace V] (ha : ∀ n k, ‖a n k‖ ≤ M k) (hM : ConvergesTo M T) :
    ∃ s : reciprocals → V,
      (∀ x, ConvergesAbsolutely (fun k => term a k x) ∧ ConvergesTo (fun k => term a k x) (s x)) ∧
      TendstoUniformly (fun N x => ∑ k ∈ range N, term a k x) s atTop :=
  let ⟨s, h1, h2, _⟩ := Majorant.majorant (f := term a) (fun k x => ha (index.symm x) k) hM
  ⟨s, h1, h2⟩

/-- Step 2. For each `N` the limit of `s_N` at `0` is the sum of the first `N` limits. -/
theorem partial_limit (hl : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) (N : ℕ) :
    LimAt (fun x => ∑ k ∈ range N, term a k x) 0 (∑ k ∈ range N, l k) := by
  rw [limAt_zero_iff]
  simp only [term_point]
  exact tendsto_finsetSum _ fun k _ => hl k

/-- Step 2. The bounds pass to the limit, so the series of the limits converges absolutely. -/
theorem limits_absolutely (ha : ∀ n k, ‖a n k‖ ≤ M k) (hM : ConvergesTo M T)
    (hl : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) : ConvergesAbsolutely l := by
  have hle : ∀ k, ‖l k‖ ≤ M k := fun k => le_of_tendsto' (hl k).norm fun n => ha n k
  exact Majorant.absolutely (f := fun k (_ : Unit) => l k) (fun k _ => hle k) hM ()

/-- `ana.exchange.termwise-limit.proof`. Let `‖a n k‖ ≤ M k` for all `n` and `k`, let `∑ M k`
converge, and let `a n k → l k` for `n → ∞`, for each `k`. Every row has a sum `r n`, by absolute
convergence. The series `∑ l k` converges absolutely, it has a sum `t`, and `r n → t`. -/
theorem termwise_limit [CompleteSpace V] (ha : ∀ n k, ‖a n k‖ ≤ M k) (hM : ConvergesTo M T)
    (hl : ∀ k, Tendsto (fun n => a n k) atTop (𝓝 (l k))) :
    ∃ (r : ℕ → V) (t : V), (∀ n, ConvergesAbsolutely (a n) ∧ ConvergesTo (a n) (r n)) ∧
      ConvergesAbsolutely l ∧ ConvergesTo l t ∧ Tendsto r atTop (𝓝 t) := by
  obtain ⟨s, hs, hunif⟩ := partial_uniformly ha hM
  -- Step 3. The two limits may be exchanged.
  obtain ⟨t, ht, hst⟩ := exchange_limits zero_mem_closure hunif (partial_limit hl)
  refine ⟨fun n => s (point n), t, fun n => ?_, limits_absolutely ha hM hl, ht,
    limAt_zero_iff.1 hst⟩
  simpa only [term_point] using hs (point n)

/-! ### Compound interest -/

section Exponential

open Nat (choose factorial)

/-- The factor `max (n - j) 0 / n`; it is `0` for `j ≥ n`, because the subtraction is that of `ℕ`. For
`n = 0` it is `0`, too. That row plays no part in the limit. -/
noncomputable def factor (n j : ℕ) : ℝ := ((n - j : ℕ) : ℝ) / n

theorem factor_nonneg (n j : ℕ) : 0 ≤ factor n j := by unfold factor; positivity

theorem factor_le_one (n j : ℕ) : factor n j ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n j) (Nat.cast_nonneg n)

/-- For fixed `j` the factors tend to `1`. -/
theorem factor_tendsto (j : ℕ) : Tendsto (fun n => factor n j) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - (j : ℝ) / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).const_sub 1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [factor, Nat.cast_sub hn.le, sub_div, div_self h0]

/-- The table: the `k`-th term of the binomial theorem for `(1 + x/n)ⁿ`. -/
noncomputable def entry (x : ℂ) (n k : ℕ) : ℂ := (choose n k : ℂ) * (x ^ k / (n : ℂ) ^ k)

/-- The entry is `x^k/k!` times the `k` factors `max (n - j) 0 / n` with `0 ≤ j < k`. For `1 ≤ k ≤ n` these are
`n/n`, `(n-1)/n`, …, `(n-k+1)/n`, and for `k > n` one of them is `0`. -/
theorem entry_eq (x : ℂ) (n k : ℕ) :
    entry x n k = x ^ k / (factorial k : ℂ) * ((∏ j ∈ range k, factor n j : ℝ) : ℂ) := by
  have h1 : (factorial k : ℂ) * (choose n k : ℂ) = ∏ j ∈ range k, ((n - j : ℕ) : ℂ) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n k
    rw [Nat.descFactorial_eq_prod_range] at this
    exact_mod_cast this.symm
  have h2 : (factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have h3 : ((∏ j ∈ range k, factor n j : ℝ) : ℂ)
      = (∏ j ∈ range k, ((n - j : ℕ) : ℂ)) / (n : ℂ) ^ k := by
    simp only [factor, prod_div_distrib, prod_const, card_range]
    push_cast
    rfl
  rw [h3, ← h1, entry]
  field_simp

/-- The binomial theorem: the row `n` has the sum `(1 + x/n)ⁿ`, since its entries with `k > n`
are `0`. -/
theorem row (x : ℂ) (n : ℕ) : ConvergesTo (entry x n) ((1 + x / n) ^ n) := by
  have hsum : (1 + x / n) ^ n = ∑ k ∈ range (n + 1), entry x n k := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [entry, one_pow, mul_one, div_pow, mul_comm]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with N hN
  rw [hsum]
  refine sum_subset (range_mono hN) fun k _ hk => ?_
  rw [entry, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, zero_mul]

/-- Each column: `x^k/k!` is the limit. -/
theorem column (x : ℂ) (k : ℕ) :
    Tendsto (fun n => entry x n k) atTop (𝓝 (x ^ k / (factorial k : ℂ))) := by
  have h1 : Tendsto (fun n => ∏ j ∈ range k, factor n j) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (range k) fun j _ => factor_tendsto j
  have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).const_mul (x ^ k / (factorial k : ℂ))
  rw [Complex.ofReal_one, mul_one] at h2
  exact h2.congr fun n => (entry_eq x n k).symm

/-- One bound: `|x|^k/k!`, because the factors lie between `0` and `1`. -/
theorem bound (x : ℂ) (n k : ℕ) : ‖entry x n k‖ ≤ ‖x‖ ^ k / factorial k := by
  have h0 : 0 ≤ ∏ j ∈ range k, factor n j := prod_nonneg fun j _ => factor_nonneg n j
  have h1 : ∏ j ∈ range k, factor n j ≤ 1 :=
    prod_le_one₀ (fun j _ => factor_nonneg n j) fun j _ => factor_le_one n j
  rw [entry_eq, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_right (by positivity) h1

/-- `ana.exchange.eg-exponential`. For every complex number `x` the series `∑ x^k/k!` converges
(absolutely), and its sum is the limit of `(1 + x/n)ⁿ`. -/
theorem exponential (x : ℂ) :
    ∃ e : ℂ, ConvergesAbsolutely (fun k => x ^ k / (factorial k : ℂ)) ∧
      ConvergesTo (fun k => x ^ k / (factorial k : ℂ)) e ∧
      Tendsto (fun n : ℕ => (1 + x / n) ^ n) atTop (𝓝 e) := by
  -- the series of the bounds converges by the ratio test
  have hM : ConvergesTo (fun k => ‖x‖ ^ k / (factorial k : ℝ)) (∑' k, ‖x‖ ^ k / (factorial k : ℝ)) :=
    (Real.summable_pow_div_factorial ‖x‖).hasSum.tendsto_sum_nat
  obtain ⟨r, e, hr, habs, he, hlim⟩ := termwise_limit (bound x) hM (column x)
  refine ⟨e, habs, he, hlim.congr fun n => ?_⟩
  exact tendsto_nhds_unique (hr n).2 (row x n)

end Exponential

end Arche.Lessons.First.W5Exchange.Termwise
