import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The coefficients of `∏ 1 / (1 - x ^ j y)`

Here `0 < x < 1`; in the lesson `x = 1 / p`. The number `c x k n` is the coefficient of `y ^ n` in
`∏_{j = 1}^k 1 / (1 - x ^ j y)`. A finitely supported function `l` says how often each `j ≥ 1`
occurs in a list (`l i` is the multiplicity of `j = i + 1`), and `w x l` is `x` to the sum of the
list.
-/

namespace Arche.Lessons.Next.N2Sums.Weights

open Finset Filter Topology PowerSeries

/-- The factor `1 - x ^ (i + 1) y`. -/
noncomputable def v (x : ℝ) (i : ℕ) : ℝ⟦X⟧ := 1 - C (x ^ (i + 1)) * X

/-- The coefficient `c_k(n)`. -/
noncomputable def c (x : ℝ) (k n : ℕ) : ℝ := coeff n (∏ i ∈ range k, (v x i)⁻¹)

theorem const_v (x : ℝ) (i : ℕ) : constantCoeff (v x i) ≠ 0 := by simp [v]

/-- `1 / (1 - x ^ j y) = 1 + x ^ j y + x ^ (2 j) y ^ 2 + ⋯`. -/
theorem inv_v (x : ℝ) (i : ℕ) : (v x i)⁻¹ = PowerSeries.mk fun m => (x ^ (i + 1)) ^ m := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (const_v x i)]
  ext m
  rw [v, mul_sub, mul_one, map_sub, mul_left_comm, coeff_C_mul, coeff_mk, coeff_one]
  rcases m with - | m
  · simp
  · rw [coeff_succ_mul_X, coeff_mk, ite_eq_right (Nat.succ_ne_zero m)]; ring

/-! ### Step 2: the recursion and the limit -/

/-- `(1 - x y) C_k(y) = (1 - x ^ (k + 1) y) C_k(x y)`. -/
theorem functional (x : ℝ) (k : ℕ) : v x 0 * ∏ i ∈ range k, (v x i)⁻¹ =
    v x k * rescale x (∏ i ∈ range k, (v x i)⁻¹) := by
  have h1 (i : ℕ) : rescale x (v x i)⁻¹ = (v x (i + 1))⁻¹ := by
    rw [inv_v, inv_v]
    ext m
    rw [coeff_rescale, coeff_mk, coeff_mk, pow_succ x (i + 1), mul_pow, mul_comm]
  rw [map_prod, prod_congr rfl fun i _ => h1 i]
  have h2 := (prod_range_succ (fun i => (v x i)⁻¹) k).symm.trans
    (prod_range_succ' (fun i => (v x i)⁻¹) k)
  calc v x 0 * ∏ i ∈ range k, (v x i)⁻¹
      = v x 0 * v x k * ((∏ i ∈ range k, (v x i)⁻¹) * (v x k)⁻¹) := by
        rw [mul_mul_mul_comm, mul_comm (v x k), mul_assoc,
          PowerSeries.inv_mul_cancel _ (const_v x k), mul_one]
    _ = v x k * ∏ i ∈ range k, (v x (i + 1))⁻¹ := by
        rw [h2, mul_comm (v x 0), mul_assoc, mul_left_comm (v x 0),
          PowerSeries.mul_inv_cancel _ (const_v x 0), mul_one]

theorem c_zero (x : ℝ) (k : ℕ) : c x k 0 = 1 := by
  rw [c, coeff_zero_eq_constantCoeff_apply, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [inv_v, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, pow_zero]

/-- Comparing the coefficients. -/
theorem compare (x : ℝ) (k n : ℕ) : c x k (n + 1) - x * c x k n =
    x ^ (n + 1) * c x k (n + 1) - x ^ (k + 1 + n) * c x k n := by
  have h := congrArg (coeff (n + 1)) (functional x k)
  rw [v, v, sub_mul, sub_mul, one_mul, one_mul, map_sub, map_sub, mul_assoc, mul_assoc,
    coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_rescale, coeff_rescale,
    zero_add, pow_one, ← mul_assoc, ← pow_add] at h
  exact h

variable {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
include h0 h1

theorem pow_lt (i : ℕ) : x ^ (i + 1) < 1 := pow_lt_one₀ h0.le h1 (Nat.succ_ne_zero i)

/-- `c_k(n)` as a multiple of `c_k(n - 1)`. -/
theorem c_succ (k n : ℕ) :
    c x k (n + 1) = (x - x ^ (k + 1 + n)) / (1 - x ^ (n + 1)) * c x k n := by
  have h := compare x k n
  have h2 : 1 - x ^ (n + 1) ≠ 0 := (sub_pos.2 (pow_lt h0 h1 n)).ne'
  rw [div_mul_eq_mul_div, eq_div_iff h2]
  linarith

/-- For `k → ∞` the number `c_k(n)` tends to a finite product. -/
theorem c_tendsto (n : ℕ) : Tendsto (fun k => c x k n) atTop
    (𝓝 (∏ i ∈ range n, x / (1 - x ^ (i + 1)))) := by
  induction n with
  | zero => simp only [c_zero, range_zero, prod_empty]; exact tendsto_const_nhds
  | succ n ih =>
    rw [prod_range_succ, mul_comm]
    refine Tendsto.congr (fun k => (c_succ h0 h1 k n).symm) (Tendsto.mul ?_ ih)
    refine Tendsto.div_const ?_ _
    have h2 : Tendsto (fun k : ℕ => x ^ (k + (1 + n))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat (1 + n))
    simpa [add_assoc] using h2.const_sub x

/-! ### Step 3: the sum over all lists -/

omit h0 h1 in
variable (x) in
/-- `x` to the sum of the list in which `i + 1` occurs `l i` times. -/
noncomputable def w (l : ℕ →₀ ℕ) : ℝ := l.prod fun i m => (x ^ (i + 1)) ^ m

omit h1 in
theorem w_nonneg (l : ℕ →₀ ℕ) : 0 ≤ w x l :=
  prod_nonneg fun _ _ => pow_nonneg (pow_nonneg h0.le _) _

omit h0 h1 in
/-- `c_k(n)` is the sum of `x ^ (j₁ + ⋯ + j_n)` over all `1 ≤ j₁ ≤ ⋯ ≤ j_n ≤ k`. -/
theorem c_eq_sum (k n : ℕ) : c x k n = ∑ l ∈ (range k).finsuppAntidiag n, w x l := by
  rw [c, coeff_prod]
  refine sum_congr rfl fun l hl => ?_
  rw [w, Finsupp.prod_of_support_subset l (mem_finsuppAntidiag.1 hl).2 _ fun i _ => pow_zero _]
  exact prod_congr rfl fun i _ => by rw [inv_v, coeff_mk]

omit h1 in
theorem c_nonneg (k n : ℕ) : 0 ≤ c x k n := by
  rw [c_eq_sum]; exact sum_nonneg fun l _ => w_nonneg h0 l

/-- Adding over all `n` gives the product of the values of the factors. -/
theorem c_hasSum (k : ℕ) : HasSum (c x k) (∏ i ∈ range k, (1 - x ^ (i + 1))⁻¹) := by
  induction k with
  | zero =>
    rw [range_zero, prod_empty]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext n
    rw [c, range_zero, prod_empty, coeff_one]
  | succ k ih =>
    have g := hasSum_geometric_of_lt_one (pow_nonneg h0.le (k + 1)) (pow_lt h0 h1 k)
    have n1 : Summable fun n => ‖c x k n‖ :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (c_nonneg h0 k n)).symm
    have n2 : Summable fun n => ‖(x ^ (k + 1)) ^ n‖ :=
      g.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have e (n : ℕ) : c x (k + 1) n =
        ∑ z ∈ antidiagonal n, c x k z.1 * (x ^ (k + 1)) ^ z.2 := by
      rw [c, prod_range_succ, coeff_mul]
      exact sum_congr rfl fun z _ => by rw [inv_v x k, coeff_mk, c]
    have s := (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 n2).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 n2, ih.tsum_eq, g.tsum_eq,
      ← prod_range_succ (fun i => (1 - x ^ (i + 1))⁻¹)] at s
    exact s.congr_fun e

/-- The infinite product is finite. -/
theorem multipliable : Multipliable fun i : ℕ => (1 - x ^ (i + 1))⁻¹ := by
  have pos (i : ℕ) : 0 < 1 - x ^ (i + 1) := sub_pos.2 (pow_lt h0 h1 i)
  have s : Summable fun i : ℕ => ‖x ^ (i + 1) / (1 - x ^ (i + 1))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      ((summable_geometric_of_lt_one h0.le h1).mul_right (x / (1 - x)))
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (pos i).le), pow_succ, mul_div_assoc]
    have h2 : x ^ i * x ≤ x := mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1.le)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left h0.le (sub_pos.2 h1) (by linarith)) (by positivity)
  refine (multipliable_one_add_of_summable s).congr fun i => ?_
  have := (pos i).ne'
  field_simp
  ring

theorem partial_le (k : ℕ) :
    ∏ i ∈ range k, (1 - x ^ (i + 1))⁻¹ ≤ ∏' i : ℕ, (1 - x ^ (i + 1))⁻¹ := by
  have pos (i : ℕ) : 0 < 1 - x ^ (i + 1) := sub_pos.2 (pow_lt h0 h1 i)
  refine (monotone_nat_of_le_succ fun k => ?_).ge_of_tendsto
    (multipliable h0 h1).hasProd.tendsto_prod_nat k
  rw [prod_range_succ]
  refine le_mul_of_one_le_right (prod_nonneg fun i _ => (inv_pos.2 (pos i)).le) ?_
  exact (one_le_inv₀ (pos k)).2 (sub_le_self _ (by positivity))

omit h0 h1 in
/-- The lists with entries `≤ k` and fewer than `B` entries. -/
theorem sum_box (k B : ℕ) : ∑ n ∈ range B, c x k n =
    ∑ l ∈ (range B).biUnion fun n => (range k).finsuppAntidiag n, w x l := by
  rw [sum_biUnion]
  · exact sum_congr rfl fun n _ => c_eq_sum k n
  · intro m _ n _ hmn
    refine disjoint_left.2 fun l hm hn => hmn ?_
    rw [← (mem_finsuppAntidiag.1 hm).1, ← (mem_finsuppAntidiag.1 hn).1]

/-- The sum over all lists, of all lengths, is the infinite product. -/
theorem w_hasSum : HasSum (w x) (∏' i : ℕ, (1 - x ^ (i + 1))⁻¹) := by
  have cn := c_nonneg h0
  -- Every finite set of lists lies in a box.
  have bound (T : Finset (ℕ →₀ ℕ)) : ∑ l ∈ T, w x l ≤ ∏' i : ℕ, (1 - x ^ (i + 1))⁻¹ := by
    let k := (T.sup fun l => l.support.sup id) + 1
    let B := (T.sup fun l => ∑ i ∈ range k, l i) + 1
    have sub : T ⊆ (range B).biUnion fun n => (range k).finsuppAntidiag n := by
      intro l hl
      rw [mem_biUnion]
      refine ⟨∑ i ∈ range k, l i, mem_range.2 (Nat.lt_succ_of_le
        (le_sup (f := fun l : ℕ →₀ ℕ => ∑ i ∈ range k, l i) hl)), mem_finsuppAntidiag.2
          ⟨rfl, fun i hi => mem_range.2 (Nat.lt_succ_of_le ?_)⟩⟩
      exact (le_sup (f := id) hi).trans (le_sup (f := fun l : ℕ →₀ ℕ => l.support.sup id) hl)
    calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun l _ _ => w_nonneg h0 l
      _ = ∑ n ∈ range B, c x k n := (sum_box k B).symm
      _ ≤ _ := sum_le_hasSum _ (fun n _ => cn k n) (c_hasSum h0 h1 k)
      _ ≤ _ := partial_le h0 h1 k
  have s : Summable (w x) := summable_of_sum_le (w_nonneg h0) bound
  have e : ∑' l, w x l = ∏' i : ℕ, (1 - x ^ (i + 1))⁻¹ := by
    refine le_antisymm (s.tsum_le_of_sum_le bound) ?_
    refine le_of_tendsto' (multipliable h0 h1).hasProd.tendsto_prod_nat fun k => ?_
    refine le_of_tendsto' (c_hasSum h0 h1 k).tendsto_sum_nat fun B => ?_
    rw [sum_box]
    exact s.sum_le_tsum _ fun l _ => w_nonneg h0 l
  rw [← e]; exact s.hasSum

/-- The limit `c(n)` is the sum over all `1 ≤ j₁ ≤ ⋯ ≤ j_n`. -/
theorem limit_hasSum (n : ℕ) : HasSum (fun l : {l : ℕ →₀ ℕ // l.degree = n} => w x l)
    (∏ i ∈ range n, x / (1 - x ^ (i + 1))) := by
  classical
  have s : Summable fun l : {l : ℕ →₀ ℕ // l.degree = n} => w x l :=
    (w_hasSum h0 h1).summable.subtype _
  have deg {k : ℕ} {l : ℕ →₀ ℕ} (h : l.support ⊆ range k) : l.degree = ∑ i ∈ range k, l i := by
    rw [Finsupp.degree_apply]
    exact sum_subset h fun i _ hi => Finsupp.notMem_support_iff.1 hi
  let F : ℕ → Finset {l : ℕ →₀ ℕ // l.degree = n} := fun k =>
    ((range k).finsuppAntidiag n).subtype _
  have hF {k : ℕ} {l : {l : ℕ →₀ ℕ // l.degree = n}} : l ∈ F k ↔ l.1.support ⊆ range k := by
    rw [mem_subtype, mem_finsuppAntidiag]
    exact ⟨fun h => h.2, fun h => ⟨by rw [← deg h, l.2], h⟩⟩
  have t : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab l hl => ?_) fun l => ?_
    · exact hF.2 ((hF.1 hl).trans (range_mono hab))
    · exact ⟨l.1.support.sup id + 1, hF.2 fun i hi =>
        mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩
  have h2 := s.hasSum.comp t
  have h3 (k : ℕ) : ∑ l ∈ F k, w x l.1 = c x k n := by
    rw [c_eq_sum]
    refine sum_subtype_of_mem (w x) fun l hl => ?_
    rw [deg (mem_finsuppAntidiag.1 hl).2]; exact (mem_finsuppAntidiag.1 hl).1
  rw [← tendsto_nhds_unique (Tendsto.congr h3 h2) (c_tendsto h0 h1 n)]
  exact s.hasSum

/-- `∑_n c(n) = ∏_j 1 / (1 - x ^ j)`. -/
theorem limits_hasSum : HasSum (fun n => ∏ i ∈ range n, x / (1 - x ^ (i + 1)))
    (∏' i : ℕ, (1 - x ^ (i + 1))⁻¹) :=
  ((Equiv.sigmaFiberEquiv (Finsupp.degree : (ℕ →₀ ℕ) → ℕ)).hasSum_iff.2 (w_hasSum h0 h1)).sigma
    fun n => limit_hasSum h0 h1 n

end Arche.Lessons.Next.N2Sums.Weights
