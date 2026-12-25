import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Arche.Lessons.First.W5Operators.DualNorm

/-!
# A functional that does not reach its norm

Certificate for `ana.operators.false-attained.witness`. The space `c₀` of the real sequences with
limit `0` is Mathlib's `C₀(ℕ, ℝ)` with the supremum norm. The terms are counted from `0`, so the
weights are `2^{-(n+1)}`.
-/

open Filter Topology
open scoped ZeroAtInfty

namespace Arche.Lessons.First.W5Operators.NotAttained

/-- The refuted claim, for real Banach spaces `V ≠ {0}`. -/
def Claim : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Nontrivial V]
    (f : StrongDual ℝ V), ∃ x, ‖x‖ ≤ 1 ∧ |f x| = ‖f‖

/-! ## The space -/

/-- The null sequences. -/
abbrev c0 : Type := C₀(ℕ, ℝ)

theorem tendsto_zero (x : c0) : Tendsto (fun n => x n) atTop (𝓝 0) := by
  have h := x.zero_at_infty'
  rwa [cocompact_eq_atTop] at h

/-- Every null sequence is an element of `c0`. -/
def ofSeq (u : ℕ → ℝ) (h : Tendsto u atTop (𝓝 0)) : c0 where
  toFun := u
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [cocompact_eq_atTop]

theorem ofSeq_apply (u : ℕ → ℝ) (h : Tendsto u atTop (𝓝 0)) (n : ℕ) : ofSeq u h n = u n := rfl

theorem abs_le_norm (x : c0) (n : ℕ) : |x n| ≤ ‖x‖ := x.toBCF.norm_coe_le_norm n

theorem norm_le {x : c0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, |x n| ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := x.toBCF) hC).2 h

/-- The norm is the largest `|x n|`. -/
theorem norm_isGreatest (x : c0) : IsGreatest (Set.range fun n => |x n|) ‖x‖ := by
  refine ⟨?_, by rintro _ ⟨n, rfl⟩; exact abs_le_norm x n⟩
  by_cases h0 : ∀ n, x n = 0
  · exact ⟨0, le_antisymm (abs_le_norm x 0) (norm_le (abs_nonneg _) fun n => by simp [h0])⟩
  push Not at h0
  obtain ⟨k, hk⟩ := h0
  -- from some place on the entries are smaller than `|x k|`
  have ev : ∀ᶠ n in atTop, |x n| < |x k| := by
    have := (tendsto_zero x).abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (abs_pos.2 hk)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  obtain ⟨m, -, hm⟩ := (Finset.range (N + k + 1)).exists_max_image (fun n => |x n|) ⟨0, by simp⟩
  refine ⟨m, le_antisymm (abs_le_norm x m) (norm_le (abs_nonneg _) fun n => ?_)⟩
  by_cases hn : n < N + k + 1
  · exact hm n (Finset.mem_range.2 hn)
  · exact (hN n (by omega)).le.trans (hm k (Finset.mem_range.2 (by omega)))

/-! ## The functional -/

/-- The weights `2^{-(n+1)}` have the sum `1`. -/
theorem hasSum_weights : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
    (1 / 2)
  norm_num at this
  simpa [pow_succ'] using this

theorem abs_term_le (x : c0) (n : ℕ) :
    |(1 / 2 : ℝ) ^ (n + 1) * x n| ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖x‖ := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ (n + 1))]
  exact mul_le_mul_of_nonneg_left (abs_le_norm x n) (by positivity)

theorem summable_abs (x : c0) : Summable fun n : ℕ => |(1 / 2 : ℝ) ^ (n + 1) * x n| :=
  .of_nonneg_of_le (fun _ => abs_nonneg _) (abs_term_le x) (hasSum_weights.summable.mul_right _)

theorem summable (x : c0) : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n :=
  (summable_abs x).of_abs

/-- `f x = ∑ 2^{-(n+1)} x_n` is linear. -/
noncomputable def fLinear : c0 →ₗ[ℝ] ℝ where
  toFun x := ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n
  map_add' x y := by
    rw [← (summable x).tsum_add (summable y)]
    exact tsum_congr fun n => mul_add _ _ _
  map_smul' t x := by
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun n => mul_left_comm _ _ _

/-- `|f x| ≤ ∑ 2^{-(n+1)} |x_n|`. -/
theorem abs_f_le (x : c0) : |fLinear x| ≤ ∑' n : ℕ, |(1 / 2 : ℝ) ^ (n + 1) * x n| := by
  change |∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n| ≤ _
  have h := norm_tsum_le_tsum_norm (f := fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n)
    (by simpa only [Real.norm_eq_abs] using summable_abs x)
  simpa only [Real.norm_eq_abs] using h

theorem f_bound (x : c0) : ‖fLinear x‖ ≤ 1 * ‖x‖ := by
  refine (abs_f_le x).trans ?_
  have := hasSum_weights.mul_right ‖x‖
  exact ((summable_abs x).tsum_le_tsum (abs_term_le x) this.summable).trans_eq this.tsum_eq

/-- The functional `f` in the dual space of `c0`. -/
noncomputable def f : StrongDual ℝ c0 := fLinear.mkContinuous 1 f_bound

theorem f_apply (x : c0) : f x = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * x n := rfl

/-! ## The norm is one -/

/-- The sequence of `N` ones followed by zeros. -/
def ones (N : ℕ) : c0 :=
  ofSeq (fun n => if n < N then 1 else 0) <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_right (by omega)]

theorem ones_apply (N n : ℕ) : ones N n = if n < N then 1 else 0 := rfl

theorem norm_ones_le (N : ℕ) : ‖ones N‖ ≤ 1 :=
  norm_le zero_le_one fun n => by rw [ones_apply]; split_ifs <;> simp

theorem f_ones (N : ℕ) : f (ones N) = 1 - (1 / 2) ^ N := by
  rw [f_apply, tsum_eq_sum (s := Finset.range N) fun n hn => by
    rw [ones_apply, ite_eq_right (by simpa using hn), mul_zero]]
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∀ M, ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * ones M n =
        ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) := fun M =>
      Finset.sum_congr rfl fun n hn => by
        rw [ones_apply, ite_eq_left (Finset.mem_range.1 hn), mul_one]
    rw [e] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    ring

theorem norm_f : ‖f‖ = 1 := by
  refine le_antisymm (fLinear.mkContinuous_norm_le zero_le_one f_bound) ?_
  have lim : Tendsto (fun N : ℕ => 1 - (1 / 2 : ℝ) ^ N) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub 1
  refine le_of_tendsto' lim fun N => ?_
  rw [← f_ones]
  exact (le_abs_self _).trans ((DualNorm.norm_isLUB f).1 ⟨ones N, norm_ones_le N, rfl⟩)

/-! ## It is not reached -/

theorem abs_f_lt {x : c0} (hx : ‖x‖ ≤ 1) : |f x| < 1 := by
  -- some entry has `|x m| ≤ 1/2`
  obtain ⟨m, hm⟩ : ∃ m, |x m| ≤ 1 / 2 := by
    have := (tendsto_zero x).abs
    rw [abs_zero] at this
    obtain ⟨m, hm⟩ := (this.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists
    exact ⟨m, hm.le⟩
  have pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  -- the term with the number `m` is smaller than its weight, and no term is larger
  refine (abs_f_le x).trans_lt (lt_of_lt_of_eq ?_ hasSum_weights.tsum_eq)
  refine (summable_abs x).tsum_lt_tsum (i := m) (fun n => ?_) ?_ hasSum_weights.summable
  · exact (abs_term_le x n).trans (mul_le_of_le_one_right (pos n).le hx)
  · rw [abs_mul, abs_of_pos (pos m)]
    nlinarith [pos m]

/-! ## Where the argument breaks, and what is true -/

/-- In finite dimension the unit ball is compact, so `|f|` has a largest value on it, the norm. -/
theorem attained_of_finiteDimensional {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (g : StrongDual 𝕜 V) :
    ∃ x, ‖x‖ ≤ 1 ∧ ‖g x‖ = ‖g‖ := by
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, by simp⟩ g.continuous.norm.continuousOn
  have hx : ‖x‖ ≤ 1 := by simpa using hx
  refine ⟨x, hx, le_antisymm ((DualNorm.norm_isLUB g).1 ⟨x, hx, rfl⟩) ?_⟩
  refine (DualNorm.norm_isLUB g).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax (show y ∈ Metric.closedBall (0 : V) 1 by simpa using hy)

/-- Two different sequences of ones have at least the distance `1`. -/
theorem one_le_dist {M N : ℕ} (h : M < N) : 1 ≤ dist (ones M) (ones N) := by
  rw [dist_eq_norm]
  have := abs_le_norm (ones M - ones N) M
  rw [sub_apply, ones_apply, ones_apply, ite_eq_right (lt_irrefl M),
    ite_eq_left h] at this
  simpa using this

/-- No subsequence of the sequences of ones converges in `c0`. -/
theorem no_subsequence {φ : ℕ → ℕ} (hφ : StrictMono φ) (y : c0) :
    ¬ Tendsto (fun k => ones (φ k)) atTop (𝓝 y) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h.cauchySeq 1 one_pos
  exact (hN N le_rfl (N + 1) N.le_succ).not_ge (one_le_dist (hφ N.lt_succ_self))

instance : Nontrivial c0 :=
  ⟨⟨ones 1, 0, fun h => by simpa [ones_apply] using DFunLike.congr_fun h 0⟩⟩

/-- The claim is false for `c0` and `f`. -/
theorem not_claim : ¬ Claim := by
  intro claim
  obtain ⟨x, hx, e⟩ := claim c0 f
  exact (abs_f_lt hx).ne (e.trans norm_f)

/-- `ana.operators.false-attained.witness`. The space `c0` is a Banach space with the norm
`max |x n|`. The functional `f x = ∑ 2^{-(n+1)} x_n` has the value `1 - 2^{-N}` at `N` ones, the norm
`1`, and `|f x| < 1` on the unit ball. So the claim is false. In finite dimension the norm is
reached. No subsequence of the sequences of ones converges. And for each vector `x ≠ 0` some
functional of norm `1` has the value `‖x‖` at `x`. -/
theorem witness :
    (CompleteSpace c0 ∧ ∀ x : c0, IsGreatest (Set.range fun n => |x n|) ‖x‖) ∧
    (∀ x : c0, HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * x n) (f x)) ∧
    (∀ N, ‖ones N‖ ≤ 1 ∧ f (ones N) = 1 - (1 / 2) ^ N) ∧ ‖f‖ = 1 ∧
    (∀ x : c0, ‖x‖ ≤ 1 → |f x| < 1) ∧ ¬ Claim ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (g : StrongDual ℝ V), ∃ x, ‖x‖ ≤ 1 ∧ ‖g x‖ = ‖g‖) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ y : c0, ¬ Tendsto (fun k => ones (φ k)) atTop (𝓝 y)) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V), x ≠ 0 →
      ∃ g : StrongDual ℝ V, ‖g‖ = 1 ∧ g x = ‖x‖) :=
  ⟨⟨inferInstance, norm_isGreatest⟩, fun x => (summable x).hasSum,
    fun N => ⟨norm_ones_le N, f_ones N⟩, norm_f, fun _ => abs_f_lt, not_claim,
    fun _ => attained_of_finiteDimensional, fun _ hφ y => no_subsequence hφ y,
    fun _ _ _ _ hx => DualNorm.exists_functional hx⟩

end Arche.Lessons.First.W5Operators.NotAttained
