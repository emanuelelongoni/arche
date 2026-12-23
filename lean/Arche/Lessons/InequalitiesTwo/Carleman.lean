import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
import Arche.Lessons.Inequalities.Means
import Arche.Lessons.Series.Compound

/-! Sequences are indexed from `0`: the number `a_{n+1}` of the text is `a n`. -/

noncomputable section
namespace Arche.Lessons.InequalitiesTwo.Carleman
open Finset Real Filter Topology
open Arche.Lessons.Series.Compound (x)

/-- The geometric mean of the first `n + 1` terms. -/
def mean (a : ℕ → ℝ) (n : ℕ) : ℝ := (∏ k ∈ range (n + 1), a k) ^ (((n + 1 : ℕ) : ℝ)⁻¹)

/-- The factor `c_{k+1} = (k + 1) x_{k+1}`. -/
def c (k : ℕ) : ℝ := (k + 1) * x (k + 1)

lemma x_succ (k : ℕ) : x (k + 1) = ((k + 2) / (k + 1)) ^ (k + 1) := by
  unfold x
  congr 1
  push_cast
  field_simp
  ring

lemma x_one_le (k : ℕ) : 1 ≤ x (k + 1) := by
  rw [x_succ]
  exact one_le_pow₀ ((one_le_div (by positivity)).mpr (by linarith))

lemma c_pos (k : ℕ) : 0 < c k :=
  mul_pos (by positivity) (one_pos.trans_le (x_one_le k))

/-- The product of the factors telescopes. -/
lemma c_prod (n : ℕ) : ∏ k ∈ range n, c k = ((n : ℝ) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, c, x_succ, div_pow]
    push_cast
    field_simp
    ring

lemma mean_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) : 0 ≤ mean a n :=
  rpow_nonneg (prod_nonneg fun k _ => ha k) _

/-- Step 1. Balance the factors, and compare the two means. -/
lemma oneMean {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    mean a n ≤ 1 / (((n : ℝ) + 1) * (n + 2)) * ∑ k ∈ range (n + 1), c k * a k := by
  have am := (Inequalities.Means.exponential (Nat.succ_pos n) (fun i : Fin (n + 1) => c i * a i)
    fun i => mul_nonneg (c_pos i).le (ha i)).1
  rw [Fin.prod_univ_eq_prod_range (fun k => c k * a k),
    Fin.sum_univ_eq_sum_range (fun k => c k * a k), prod_mul_distrib, c_prod,
    mul_rpow (by positivity) (prod_nonneg fun k _ => ha k),
    pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero n)] at am
  change _ * mean a n ≤ _ at am
  push_cast at am
  have p : (0 : ℝ) < n + 2 := by positivity
  calc
    mean a n = ((n : ℝ) + 1 + 1) * mean a n / (n + 2) := by field_simp; ring
    _ ≤ (∑ k ∈ range (n + 1), c k * a k) / (n + 1) / (n + 2) :=
      div_le_div_of_nonneg_right am p.le
    _ = _ := by field_simp

/-- The telescoping series `∑_{n ≥ k} 1 / (n (n + 1)) = 1 / k`. -/
lemma tail (k : ℕ) :
    HasSum (fun n : ℕ => 1 / (((n + k : ℕ) + 1 : ℝ) * ((n + k : ℕ) + 2))) (1 / ((k : ℝ) + 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by positivity]
  have part (N : ℕ) : ∑ n ∈ range N, 1 / (((n + k : ℕ) + 1 : ℝ) * ((n + k : ℕ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / ((N + k : ℕ) + 1 : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp_rw [part]
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat k)
  simpa using! tendsto_const_nhds.sub lim

/-- `x_k < e`, from the tangent of the exponential function. -/
lemma x_lt (k : ℕ) : x (k + 1) < exp 1 := by
  have p : (0 : ℝ) < 1 / (k + 1 : ℕ) := by positivity
  obtain ⟨le, iff⟩ := Inequalities.Means.tangent (1 / (k + 1 : ℕ))
  have lt := le.lt_of_ne (mt iff.mp p.ne')
  calc
    x (k + 1) < exp (1 / (k + 1 : ℕ)) ^ (k + 1) :=
      pow_lt_pow_left₀ lt (by positivity) (Nat.succ_ne_zero k)
    _ = exp 1 := by
      rw [← exp_natCast_mul]
      congr 1
      field_simp

/-- Step 2. Exchange the order of summation. -/
lemma strict {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ne : ∃ n, a n ≠ 0) (sa : Summable a) :
    Summable (mean a) ∧ ∑' n, mean a n < exp 1 * ∑' n, a n := by
  -- the terms of the double series; the first index is `k`
  let F : ℕ × ℕ → ℝ := fun p =>
    if p.1 ≤ p.2 then 1 / (((p.2 : ℝ) + 1) * (p.2 + 2)) * (c p.1 * a p.1) else 0
  have Fn : 0 ≤ F := by
    intro p
    dsimp only [F]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (c_pos _).le (ha _))
    · exact le_rfl
  have inner (k : ℕ) : HasSum (fun n => F (k, n)) (x (k + 1) * a k) := by
    rw [← hasSum_nat_add_iff' k]
    have z : ∑ i ∈ range k, F (k, i) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))
    rw [z, sub_zero]
    convert (tail k).mul_right (c k * a k) using 1
    · funext n
      simp [F]
    · unfold c
      field_simp
  have dom (k) : x (k + 1) * a k ≤ exp 1 * a k := mul_le_mul_of_nonneg_right (x_lt k).le (ha k)
  have sx : Summable fun k => x (k + 1) * a k :=
    (sa.mul_left (exp 1)).of_nonneg_of_le
      (fun k => mul_nonneg (one_pos.le.trans (x_one_le k)) (ha k)) dom
  have SF : Summable F := (summable_prod_of_nonneg Fn).mpr
    ⟨fun k => (inner k).summable, by simpa only [(inner _).tsum_eq] using sx⟩
  have other (n : ℕ) : ∑' k, F (k, n) =
      1 / (((n : ℝ) + 1) * (n + 2)) * ∑ k ∈ range (n + 1), c k * a k := by
    rw [tsum_eq_sum (s := range (n + 1)), mul_sum]
    · exact sum_congr rfl fun k hk => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))
    · intro k hk
      exact ite_eq_right fun h => hk (mem_range.mpr (Nat.lt_succ_iff.mpr h))
  have so : Summable fun n => ∑' k, F (k, n) := SF.prod_symm.prod
  have le (n : ℕ) : mean a n ≤ ∑' k, F (k, n) := (oneMean ha n).trans_eq (other n).symm
  have sm : Summable (mean a) := so.of_nonneg_of_le (mean_nonneg ha) le
  obtain ⟨i, hi⟩ := ne
  refine ⟨sm, ?_⟩
  calc
    ∑' n, mean a n ≤ ∑' n, ∑' k, F (k, n) := sm.tsum_le_tsum le so
    _ = ∑' k, ∑' n, F (k, n) := SF.tsum_comm (f := fun k n => F (k, n))
    _ = ∑' k, x (k + 1) * a k := tsum_congr fun k => (inner k).tsum_eq
    _ < ∑' k, exp 1 * a k := sx.tsum_lt_tsum dom
      (mul_lt_mul_of_pos_right (x_lt i) ((ha i).lt_of_ne' hi)) (sa.mul_left _)
    _ = exp 1 * ∑' k, a k := tsum_mul_left

/-- The limit of the numbers `x_k`. -/
lemma x_tendsto : Tendsto (fun k => x (k + 1)) atTop (𝓝 (exp 1)) := by
  have e : exp 1 = ∑' k, Series.Compound.f k := by
    rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp [Series.Compound.f]
  rw [e]
  exact (tendsto_add_atTop_iff_nat 1).mpr Series.Compound.eLimit.2

/-- The numbers `x_k` increase. -/
lemma x_mono : Monotone fun k => x (k + 1) :=
  monotone_nat_of_le_succ fun k => (Series.Compound.bernoulli.1 (k + 1) (by omega)).1

/-- The number `g_{n+1}`, the geometric mean of the reciprocals. -/
def g (n : ℕ) : ℝ := mean (fun k => 1 / ((k : ℝ) + 1)) n

/-- `(n + 1) g_n` is the geometric mean of `x_1, …, x_n`. -/
lemma g_eq (n : ℕ) : ((n : ℝ) + 2) * g n = mean (fun k => x (k + 1)) n := by
  have p : ∏ k ∈ range (n + 1), x (k + 1) =
      ((n : ℝ) + 2) ^ (n + 1) * ∏ k ∈ range (n + 1), (1 / ((k : ℝ) + 1)) := by
    have h := c_prod (n + 1)
    push_cast at h
    rw [show (n : ℝ) + 2 = n + 1 + 1 by ring, ← h, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    unfold c
    field_simp
  unfold g mean
  rw [p, mul_rpow (by positivity) (prod_nonneg fun k _ => by positivity),
    pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero n)]

lemma g_upper (n : ℕ) : ((n : ℝ) + 2) * g n ≤ exp 1 := by
  rw [g_eq, mean]
  calc
    _ ≤ (exp 1 ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine rpow_le_rpow (prod_nonneg fun k _ => one_pos.le.trans (x_one_le k)) ?_ (by positivity)
      simpa using Finset.prod_le_prod₀ (s := range (n + 1)) (fun k _ => one_pos.le.trans (x_one_le k))
        fun k _ => (x_lt k).le
    _ = exp 1 := pow_rpow_inv_natCast (exp_pos 1).le (Nat.succ_ne_zero n)

/-- The lower bound: the first `K` factors are at least `1`, the others at least the next one. -/
lemma g_lower (K n : ℕ) (h : K ≤ n) :
    x (K + 1) ^ (1 - (K : ℝ) * (1 / ((n : ℝ) + 1))) ≤ ((n : ℝ) + 2) * g n := by
  rw [g_eq, mean]
  have X0 := one_pos.le.trans (x_one_le K)
  have low : x (K + 1) ^ (n + 1 - K) ≤ ∏ k ∈ range (n + 1), x (k + 1) := by
    rw [← prod_range_mul_prod_Ico _ (show K ≤ n + 1 by omega)]
    have A : 1 ≤ ∏ k ∈ range K, x (k + 1) := one_le_prod₀ fun k _ => x_one_le k
    have B : x (K + 1) ^ (n + 1 - K) ≤ ∏ k ∈ Ico K (n + 1), x (k + 1) := by
      rw [← Nat.card_Ico, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => X0) fun k hk => x_mono (mem_Ico.mp hk).1
    exact B.trans (le_mul_of_one_le_left ((pow_nonneg X0 _).trans B) A)
  calc
    _ = (x (K + 1) ^ (n + 1 - K)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← rpow_natCast, ← rpow_mul X0, Nat.cast_sub (by omega)]
      congr 1
      push_cast
      field_simp
    _ ≤ _ := rpow_le_rpow (pow_nonneg X0 _) low (by positivity)

/-- Step 3. `n g_n` tends to `e`. -/
lemma g_tendsto : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * g n) atTop (𝓝 (exp 1)) := by
  have first : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * g n) atTop (𝓝 (exp 1)) := by
    refine tendsto_order.mpr ⟨fun u hu => ?_, fun u hu => .of_forall fun n => (g_upper n).trans_lt hu⟩
    obtain ⟨K, hK⟩ := ((tendsto_order.mp x_tendsto).1 u hu).exists
    have ex : Tendsto (fun n : ℕ => 1 - (K : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K : ℝ))
    have lim := (tendsto_const_nhds (x := x (K + 1))).rpow ex (.inl (one_pos.trans_le (x_one_le K)).ne')
    rw [rpow_one] at lim
    filter_upwards [(tendsto_order.mp lim).1 u hK, eventually_ge_atTop K] with n h1 h2
      using h1.trans_le (g_lower K n h2)
  have ratio : Tendsto (fun n : ℕ => 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using! tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  have prod := ratio.mul first
  rw [one_mul] at prod
  refine prod.congr fun n => ?_
  push_cast
  field_simp
  ring

/-- Step 4. The partial sums of the harmonic series show that the constant is optimal. -/
lemma optimal {C : ℝ} (hC : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → {n | a n ≠ 0}.Finite →
    ∑' n, mean a n ≤ C * ∑' n, a n) : exp 1 ≤ C := by
  let H := fun N : ℕ => ∑ n ∈ range N, 1 / ((n : ℝ) + 1)
  have Hinf : Tendsto H atTop atTop := tendsto_sum_range_one_div_nat_succ_atTop
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.mp g_tendsto).1 (exp 1 - ε) (by linarith))
  have each (N : ℕ) (hN : K ≤ N) : (exp 1 - ε) * (H N - H K) ≤ C * H N := by
    let a : ℕ → ℝ := fun n => if n < N then 1 / ((n : ℝ) + 1) else 0
    have a0 (n) : 0 ≤ a n := by dsimp only [a]; split_ifs <;> positivity
    have out (n) (hn : n ∉ range N) : a n = 0 := ite_eq_right (mt mem_range.mpr hn)
    have fin : {n | a n ≠ 0}.Finite :=
      (range N).finite_toSet.subset fun n hn => by_contra fun h => hn (out n h)
    have key := hC a a0 fin
    have sumA : ∑' n, a n = H N := by
      rw [tsum_eq_sum out]
      exact sum_congr rfl fun n hn => ite_eq_left (mem_range.mp hn)
    have zero (n) (hn : n ∉ range N) : mean a n = 0 := by
      unfold mean
      rw [prod_eq_zero (self_mem_range_succ n) (out n hn)]
      exact zero_rpow (by positivity)
    have same (n) (hn : n ∈ range N) : mean a n = g n := by
      unfold g mean
      congr 1
      refine prod_congr rfl fun k hk => ite_eq_left ?_
      have := mem_range.mp hn
      have := mem_range.mp hk
      omega
    rw [sumA, tsum_eq_sum zero, sum_congr rfl same] at key
    refine le_trans ?_ key
    rw [← sum_Ico_eq_sub _ hN, mul_sum, ← sum_range_add_sum_Ico _ hN]
    have low : ∑ n ∈ Ico K N, (exp 1 - ε) * (1 / ((n : ℝ) + 1)) ≤ ∑ n ∈ Ico K N, g n := by
      refine sum_le_sum fun n hn => ?_
      have := hK n (mem_Ico.mp hn).1
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have pos : 0 ≤ ∑ n ∈ range K, g n :=
      sum_nonneg fun n _ => mean_nonneg (fun k => by positivity) n
    linarith
  by_contra bad
  have p : 0 < exp 1 - ε - C := by linarith
  obtain ⟨N, h1, h2⟩ := ((Hinf.const_mul_atTop p).eventually_gt_atTop
    ((exp 1 - ε) * H K)).and (eventually_ge_atTop K) |>.exists
  linarith [each N h2]

/-- ana.inequalities-two.carleman.proof. The series on the left converges, the inequality is
strict, and `e` is the least constant, even for sequences with finitely many terms. -/
theorem carleman :
    (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∃ n, a n ≠ 0) → Summable a →
      Summable (fun n : ℕ => (∏ k ∈ range (n + 1), a k) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ∧
      ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ (((n + 1 : ℕ) : ℝ)⁻¹) < exp 1 * ∑' n, a n) ∧
    ∀ C : ℝ, (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → {n | a n ≠ 0}.Finite →
      ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ (((n + 1 : ℕ) : ℝ)⁻¹) ≤ C * ∑' n, a n) →
      exp 1 ≤ C :=
  ⟨fun _ => strict, fun _ => optimal⟩

/-- The remark in the statement: the arithmetic means of `1, 0, 0, …` are not summable. -/
theorem arithmetic_means_fail : let a : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    ¬ Summable fun n : ℕ => (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) := by
  intro a h
  have e (n : ℕ) : ∑ k ∈ range (n + 1), a k = 1 := by simp [a]
  simp_rw [e] at h
  exact not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h))

end Arche.Lessons.InequalitiesTwo.Carleman
