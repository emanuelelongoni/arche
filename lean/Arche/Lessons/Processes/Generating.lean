import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Critical branching, the analytic part: a generating function `f` with `f(1) = f'(1) = 1` near `1`, and
the recursion `q₀ = 0`, `qₙ₊₁ = f(qₙ)`. The family itself is in `Branching.lean`.
-/

open Filter Finset
open scoped Topology
namespace Arche.Lessons.Processes.Generating
noncomputable section

variable {p : ℕ → ℝ} {v : ℝ}

/-- `f(s) = ∑ pₖ sᵏ`. -/
def gen (p : ℕ → ℝ) (s : ℝ) : ℝ := ∑' k, p k * s ^ k

/-- The remainder of Taylor's formula for `sᵏ` at `1`, divided by `(1-s)²`. -/
def rem (k : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range k, ∑ i ∈ range j, s ^ i

lemma rem_eq (k : ℕ) (s : ℝ) : s ^ k = 1 + k * (s - 1) + (1 - s) ^ 2 * rem k s := by
  have h (j : ℕ) : (1 - s) * ∑ i ∈ range j, s ^ i = 1 - s ^ j := mul_neg_geom_sum s j
  have : (1 - s) * rem k s = ∑ j ∈ range k, (1 - s ^ j) := by
    rw [rem, mul_sum]; exact sum_congr rfl fun j _ => h j
  have e : (1 - s) * rem k s = k - ∑ j ∈ range k, s ^ j := by rw [this]; simp [sum_sub_distrib]
  linear_combination h k - (1 - s) * e

lemma rem_one (k : ℕ) : rem k 1 = (((k : ℝ) - 1) ^ 2 + (k - 1)) / 2 := by
  have : rem k 1 = ∑ j ∈ range k, (j : ℝ) := by simp [rem]
  rw [this]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih (by simp [rem])]; push_cast; ring

lemma rem_nonneg (k : ℕ) {s : ℝ} (h : 0 ≤ s) : 0 ≤ rem k s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg h _

lemma rem_le (k : ℕ) {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) : rem k s ≤ rem k 1 :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => pow_le_pow_left₀ h h' _

/-- `p` is a distribution on the numbers `0, 1, 2, …` with the mean `1` and the variance `v > 0`. -/
structure Critical (p : ℕ → ℝ) (v : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ p k
  total : HasSum p 1
  mean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1
  variance : HasSum (fun k : ℕ => ((k : ℝ) - 1) ^ 2 * p k) v
  pos : 0 < v

namespace Critical
variable (h : Critical p v)
include h

lemma sum_rem : HasSum (fun k => p k * rem k 1) (v / 2) := by
  convert ((h.variance.add (h.mean.sub h.total)).div_const 2) using 1
  · funext k; rw [rem_one]; ring
  · ring

lemma summable_rem {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Summable fun k => p k * rem k s :=
  .of_nonneg_of_le (fun k => mul_nonneg (h.nonneg k) (rem_nonneg k hs))
    (fun k => mul_le_mul_of_nonneg_left (rem_le k hs hs') (h.nonneg k)) h.sum_rem.summable

/-- Taylor's formula with the exact remainder: `f(s) = s + (1-s)² ∑ pₖ rₖ(s)`. -/
lemma taylor {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    gen p s = s + (1 - s) ^ 2 * ∑' k, p k * rem k s := by
  have a := (h.total.add (h.mean.mul_right (s - 1))).add
    ((h.summable_rem hs hs').hasSum.mul_left ((1 - s) ^ 2))
  rw [gen]
  convert a.tsum_eq using 1
  · exact tsum_congr fun k => by rw [rem_eq k s]; ring
  · ring

/-- The remainders tend to `σ²/2`, because all terms increase with `s`. -/
lemma tendsto_rem : Tendsto (fun s => ∑' k, p k * rem k s) (𝓝[<] 1) (𝓝 (v / 2)) := by
  rw [← h.sum_rem.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence h.sum_rem.summable (fun k => ?_) ?_
  · have : Continuous fun s => p k * rem k s := by unfold rem; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs k
    rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg k) (rem_nonneg k hs.1))]
    exact mul_le_mul_of_nonneg_left (rem_le k hs.1 hs.2.le) (h.nonneg k)

/-- As the variance is positive and the mean is `1`, some `pₖ` with `k ≥ 2` is positive. -/
lemma exists_two : ∃ k, 2 ≤ k ∧ 0 < p k := by
  by_contra! H
  have z (k : ℕ) (hk : 2 ≤ k) : p k = 0 := le_antisymm (H k hk) (h.nonneg k)
  have m := h.mean.unique (hasSum_single 1 fun k hk => by
    rcases Nat.lt_or_ge k 2 with h' | h'
    · have : k = 0 := by omega
      simp [this]
    · simp [z k h'])
  have t := h.total.unique (hasSum_sum_of_ne_finset_zero (s := range 2) fun k hk =>
    z k (not_lt.mp (by simpa only [mem_range] using hk)))
  have w := h.variance.unique (hasSum_sum_of_ne_finset_zero (s := range 2) fun k hk => by
    simp only [z k (not_lt.mp (by simpa only [mem_range] using hk)), mul_zero])
  simp [sum_range_succ] at m t w
  linarith [h.pos]

lemma rem_pos {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : 0 < ∑' k, p k * rem k s := by
  obtain ⟨k, hk, pk⟩ := h.exists_two
  refine (h.summable_rem hs hs').tsum_pos (fun k => mul_nonneg (h.nonneg k) (rem_nonneg k hs)) k
    (mul_pos pk ?_)
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hs _) ⟨1, mem_range.mpr (by omega), by simp⟩

/-- `f` lies above the diagonal. -/
lemma above {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : s < gen p s := by
  rw [h.taylor hs hs'.le]
  have := mul_pos (pow_pos (sub_pos.mpr hs') 2) (h.rem_pos hs hs'.le)
  linarith

lemma summable_pow {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Summable fun k => p k * s ^ k :=
  .of_nonneg_of_le (fun k => mul_nonneg (h.nonneg k) (pow_nonneg hs k))
    (fun k => mul_le_of_le_one_right (h.nonneg k) (pow_le_one₀ hs hs')) h.total.summable

lemma below_one {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : gen p s < 1 := by
  obtain ⟨k, hk, pk⟩ := h.exists_two
  rw [gen, ← h.total.tsum_eq]
  exact (h.summable_pow hs hs'.le).tsum_lt_tsum
    (fun k => mul_le_of_le_one_right (h.nonneg k) (pow_le_one₀ hs hs'.le))
    (mul_lt_of_lt_one_right pk (pow_lt_one₀ hs hs' (by omega))) h.total.summable

lemma continuousOn : ContinuousOn (gen p) (Set.Icc 0 1) := by
  refine continuousOn_tsum (fun k => by fun_prop) h.total.summable fun k s hs => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg k) (pow_nonneg hs.1 k))]
  exact mul_le_of_le_one_right (h.nonneg k) (pow_le_one₀ hs.1 hs.2)

/-- Step 1: `1/(1-f(s)) - 1/(1-s) → σ²/2` for `s → 1` from below. -/
theorem reciprocal :
    Tendsto (fun s => 1 / (1 - gen p s) - 1 / (1 - s)) (𝓝[<] 1) (𝓝 (v / 2)) := by
  have t := h.tendsto_rem
  have l : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ => 1 - s := by fun_prop
    simpa using (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have k := t.div (tendsto_const_nhds.sub (l.mul t) : Tendsto _ _ (𝓝 (1 - 0 * (v / 2)))) (by simp)
  simp only [zero_mul, sub_zero, div_one] at k
  refine k.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
  have a := h.taylor hs.1 hs.2.le
  have b := h.below_one hs.1 hs.2
  simp only [Pi.div_apply]
  set H := ∑' k, p k * rem k s
  have c : 1 - gen p s = (1 - s) * (1 - (1 - s) * H) := by rw [a]; ring
  have d : 1 - s ≠ 0 := by linarith [hs.2]
  have e : 1 - (1 - s) * H ≠ 0 := fun e => by rw [e, mul_zero] at c; linarith
  rw [c, div_sub_div _ _ (mul_ne_zero d e) d, div_eq_div_iff e (mul_ne_zero (mul_ne_zero d e) d)]
  ring

variable {q : ℕ → ℝ} (q0 : q 0 = 0) (qs : ∀ n, q (n + 1) = gen p (q n))
include q0 qs

lemma mem (n : ℕ) : 0 ≤ q n ∧ q n < 1 := by
  induction n with
  | zero => simp [q0]
  | succ n ih => rw [qs]; exact ⟨ih.1.trans (h.above ih.1 ih.2).le, h.below_one ih.1 ih.2⟩

/-- Step 2: the probabilities of extinction are less than `1` and tend to `1`. -/
theorem extinction : Tendsto q atTop (𝓝[<] 1) := by
  have m := h.mem q0 qs
  have inc : Monotone q := monotone_nat_of_le_succ fun n => by
    rw [qs]; exact (h.above (m n).1 (m n).2).le
  have l := tendsto_atTop_ciSup inc ⟨1, by rintro _ ⟨n, rfl⟩; exact (m n).2.le⟩
  set r := ⨆ n, q n
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto l
    (.of_forall fun n => ⟨(m n).1, (m n).2.le⟩)
  have fix : gen p r = r := by
    refine tendsto_nhds_unique ((h.continuousOn r hr).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨l, .of_forall fun n => ⟨(m n).1, (m n).2.le⟩⟩)) ?_
    simpa [Function.comp_def, qs] using l.comp (tendsto_add_atTop_nat 1)
  have one : r = 1 := by
    by_contra e
    exact (h.above hr.1 (lt_of_le_of_ne hr.2 e)).ne' fix
  exact tendsto_nhdsWithin_iff.mpr ⟨one ▸ l, .of_forall fun n => (m n).2⟩

/-- Step 3: the means of the differences converge, so `1/(n(1-qₙ)) → σ²/2`. -/
theorem speed : Tendsto (fun n : ℕ => 1 / (1 - q n) / n) atTop (𝓝 (v / 2)) := by
  have d : Tendsto (fun n => 1 / (1 - q (n + 1)) - 1 / (1 - q n)) atTop (𝓝 (v / 2)) := by
    simpa [Function.comp_def, qs] using h.reciprocal.comp (h.extinction q0 qs)
  have c := d.cesaro.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at c
  refine c.congr fun n => ?_
  rw [sum_range_sub fun n => 1 / (1 - q n), q0]
  ring

end Critical

end
end Arche.Lessons.Processes.Generating
