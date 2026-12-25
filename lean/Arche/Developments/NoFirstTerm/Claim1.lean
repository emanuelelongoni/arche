import Arche.Lessons.First.W4Topology.UnorderedSums

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim1

/-!
Certificate for the claim `m1` of `dev.top.filters.unordered-sums.no-first-term`: the opening with
its pause, and the section "All finite sums at once" with the pause on the alternating series.

The definition of the unordered sum stands here too, and the other claims and the drills use it. A
family is a function `a : ι → ℝ` on any type `ι`, and finite sets of indices are `Finset ι`.
-/

open Set Filter Topology Arche.Lessons.First.W4Topology

/-- `s` is the unordered sum of the family `a`: for every `ε > 0` there is a finite set `E` such that
the sum over every finite set `F` that contains `E` is nearer than `ε` to `s`. -/
def IsUnorderedSum {ι : Type*} (a : ι → ℝ) (s : ℝ) : Prop :=
  ∀ ε > 0, ∃ E : Finset ι, ∀ F : Finset ι, E ⊆ F → |∑ i ∈ F, a i - s| < ε

/-- The finite sums of the family are bounded from above. -/
def BoundedSums {ι : Type*} (a : ι → ℝ) : Prop := ∃ M : ℝ, ∀ E : Finset ι, ∑ i ∈ E, a i ≤ M

/-- The partial sums `a 1`, `a 1 + a 2`, … of the series `a 1 + a 2 + ⋯`. -/
def partialSum (a : ℕ+ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ UnorderedSums.upTo n, a k

/-- The series `a 1 + a 2 + ⋯` has the sum `s`: its partial sums converge to `s`. -/
def IsSeriesSum (a : ℕ+ → ℝ) (s : ℝ) : Prop := Tendsto (partialSum a) atTop (𝓝 s)

/-- The terms with the indices `1, …, n` are those of the partial sum. -/
theorem mem_upTo (n : ℕ) (k : ℕ+) : k ∈ UnorderedSums.upTo n ↔ (k : ℕ) ≤ n :=
  UnorderedSums.mem_upTo n k

/-- The unordered sum is the limit of the net of all finite sums. -/
theorem iff_converges {ι : Type*} (a : ι → ℝ) (s : ℝ) :
    IsUnorderedSum a s ↔ NumberNets.Converges (UnorderedSums.fin a) s :=
  (NumberNets.converges_iff _ _).symm

/-- It is the same as the sum `HasSum` of Mathlib. -/
theorem iff_hasSum {ι : Type*} (a : ι → ℝ) (s : ℝ) : IsUnorderedSum a s ↔ HasSum a s := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  rfl

/-- If all finite sums are at most `M`, at most `n M` of the numbers are at least `1/n`. -/
theorem few_large {ι : Type*} {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) {M : ℝ}
    (hM : ∀ E : Finset ι, ∑ i ∈ E, a i ≤ M) (n : ℕ+) :
    {i | 1 / (n : ℝ) ≤ a i}.Finite ∧ ({i | 1 / (n : ℝ) ≤ a i}.ncard : ℝ) ≤ n * M := by
  have h1 := UnorderedSums.large_finite (a := a) (M := M)
    (fun E => by simpa only [UnorderedSums.fin, abs_of_nonneg (h _)] using hM E) n.natPred
  have h2 : ((n.natPred : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast PNat.natPred_add_one n
  simpa only [h2, abs_of_nonneg (h _)] using h1

/-- Positive numbers whose finite sums are bounded are at most countably many. -/
theorem countable_of_bounded {ι : Type*} {a : ι → ℝ} (h : ∀ i, 0 < a i) (hb : BoundedSums a) :
    Countable ι := by
  obtain ⟨M, hM⟩ := hb
  have key : (univ : Set ι) = ⋃ n : ℕ+, {i | 1 / (n : ℝ) ≤ a i} := by
    refine (eq_univ_of_forall fun i => mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h i)
    exact ⟨n.succPNat, by simpa using hn.le⟩
  rw [← countable_univ_iff, key]
  exact countable_iUnion fun n => (few_large (fun i => (h i).le) hM n).1.countable

/-- A positive number for each element of an uncountable set: the finite sums exceed every bound. -/
theorem exceeds {ι : Type*} [Uncountable ι] {a : ι → ℝ} (h : ∀ i, 0 < a i) (M : ℝ) :
    ∃ E : Finset ι, M < ∑ i ∈ E, a i := by
  by_contra! hM
  exact not_countable (α := ι) (countable_of_bounded h ⟨M, hM⟩)

/-- The numbers `1/2, 1/4, 1/8, …` have the unordered sum `1`. -/
theorem halves : HasSum (fun n : ℕ+ => (1 / 2 : ℝ) ^ (n : ℕ)) 1 := by
  rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
  have h := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  norm_num at h
  refine h.congr_fun fun n => ?_
  simp [pow_succ]

/-- The series `1 - 1/2 + 1/3 - ⋯` has a sum strictly between `1/2` and `1`. -/
theorem alternating : ∃ s, 1 / 2 < s ∧ s < 1 ∧ IsSeriesSum UnorderedSums.altTerm s := by
  obtain ⟨s, hs⟩ := UnorderedSums.alternating_converges
  have hd : Antitone fun n : ℕ => 1 / ((n : ℝ) + 1) := fun m n h =>
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ n := by exact_mod_cast h
                                                 linarith)
  have hs' : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (1 / ((i : ℝ) + 1))) atTop
      (𝓝 s) := by
    refine hs.congr fun n => ?_
    rw [UnorderedSums.fin_upTo]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [UnorderedSums.altTerm, Nat.succPNat_coe, Nat.succ_eq_add_one, pow_succ]
    push_cast
    ring
  have h1 := hd.alternating_series_le_tendsto hs' 2
  have h2 := hd.tendsto_le_alternating_series hs' 1
  norm_num [Finset.sum_range_succ] at h1 h2
  exact ⟨s, by linarith, by linarith, hs⟩

/-- The terms of this series have no unordered sum. -/
theorem alternating_no_sum :
    ¬ ∃ s, IsUnorderedSum (fun k : ℕ+ => (-1 : ℝ) ^ ((k : ℕ) + 1) / (k : ℕ)) s := by
  rintro ⟨s, hs⟩
  exact UnorderedSums.false_unordered_series.2.1 ⟨s, (iff_converges _ _).1 hs⟩

/-- The claim `m1`.
1. If every element of an uncountable set gets a positive number, some finite sum exceeds `M`,
   whatever `M` is.
2. In particular this holds for a positive number for each real `t`.
3. The reason: if nonnegative numbers have finite sums of at most `M`, at most `n M` of them are at
   least `1/n`.
4. For `1/2, 1/4, 1/8, …` all finite sums are at most `1`.
5. A family has at most one unordered sum.
6. The series `1 - 1/2 + 1/3 - ⋯` has a sum strictly between `1/2` and `1`.
7. After every finite set of its terms one can add terms with odd numbers, which are positive, so
   that the sum exceeds any `C`.
8. Its terms have no unordered sum. -/
theorem certificate :
    (∀ (ι : Type*) [Uncountable ι] (a : ι → ℝ), (∀ i, 0 < a i) →
      ∀ M : ℝ, ∃ E : Finset ι, M < ∑ i ∈ E, a i) ∧
    (∀ a : ℝ → ℝ, (∀ t, 0 < a t) → ∀ M : ℝ, ∃ E : Finset ℝ, M < ∑ t ∈ E, a t) ∧
    (∀ (ι : Type*) (a : ι → ℝ), (∀ i, 0 ≤ a i) → ∀ M : ℝ, (∀ E : Finset ι, ∑ i ∈ E, a i ≤ M) →
      ∀ n : ℕ+, {i | 1 / (n : ℝ) ≤ a i}.Finite ∧ ({i | 1 / (n : ℝ) ≤ a i}.ncard : ℝ) ≤ n * M) ∧
    (∀ E : Finset ℕ+, ∑ n ∈ E, (1 / 2 : ℝ) ^ (n : ℕ) ≤ 1) ∧
    (∀ (ι : Type*) (a : ι → ℝ) (s t : ℝ), IsUnorderedSum a s → IsUnorderedSum a t → s = t) ∧
    (∃ s, 1 / 2 < s ∧ s < 1 ∧ IsSeriesSum (fun k => (-1) ^ ((k : ℕ) + 1) / (k : ℕ)) s) ∧
    (∀ (E : Finset ℕ+) (C : ℝ), ∃ F, E ⊆ F ∧ (∀ k ∈ F, k ∉ E → Odd (k : ℕ)) ∧
      C < ∑ k ∈ F, (-1 : ℝ) ^ ((k : ℕ) + 1) / (k : ℕ)) ∧
    ¬ ∃ s, IsUnorderedSum (fun k : ℕ+ => (-1 : ℝ) ^ ((k : ℕ) + 1) / (k : ℕ)) s := by
  refine ⟨fun ι _ a h M => exceeds h M, fun a h M => exceeds h M,
    fun ι a h M hM n => few_large h hM n,
    fun E => sum_le_hasSum E (fun _ _ => by positivity) halves,
    fun ι a s t hs ht => ((iff_hasSum a s).1 hs).unique ((iff_hasSum a t).1 ht), alternating,
    UnorderedSums.false_unordered_series.2.2.1, alternating_no_sum⟩

end Arche.Developments.NoFirstTerm.Claim1
