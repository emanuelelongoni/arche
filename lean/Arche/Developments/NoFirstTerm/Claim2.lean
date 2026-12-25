import Arche.Developments.NoFirstTerm.Claim1

set_option autoImplicit false

namespace Arche.Developments.NoFirstTerm.Claim2

/-!
Certificate for the claim `m2` of `dev.top.filters.unordered-sums.no-first-term`: the section "Which
families have a sum?" with the pause on rearranging, and the proof "No help without an order".
The definitions are those of `Claim1`.
-/

open Set Filter Topology Arche.Lessons.First.W4Topology Claim1

/-- The series converges absolutely: the series of the absolute values has a sum. -/
def ConvergesAbsolutely (a : ℕ+ → ℝ) : Prop := ∃ t, IsSeriesSum (fun k => |a k|) t

/-- There is an unordered sum if and only if the sums of the absolute values are bounded. -/
theorem sum_iff {ι : Type*} (a : ι → ℝ) :
    (∃ s, IsUnorderedSum a s) ↔ BoundedSums fun i => |a i| := by
  simp only [iff_converges]
  exact UnorderedSums.unordered_sums.2.2.1 a

/-- At most countably many terms are not `0`. -/
theorem countable_support {ι : Type*} {a : ι → ℝ} (h : ∃ s, IsUnorderedSum a s) :
    {i | a i ≠ 0}.Countable := by
  simp only [iff_converges] at h
  exact UnorderedSums.unordered_sums.2.2.2.1 a h

/-- For sequences the unordered sum is the sum of an absolutely convergent series. -/
theorem series_iff (a : ℕ+ → ℝ) (s : ℝ) :
    IsUnorderedSum a s ↔ ConvergesAbsolutely a ∧ IsSeriesSum a s := by
  rw [iff_converges]
  exact UnorderedSums.part_d a s

/-- An unordered sum does not change when the indices are permuted. -/
theorem reorder {ι : Type*} {a : ι → ℝ} {s : ℝ} (h : IsUnorderedSum a s) (σ : Equiv.Perm ι) :
    IsUnorderedSum (fun i => a (σ i)) s :=
  (iff_hasSum _ _).2 (σ.hasSum_iff.2 ((iff_hasSum _ _).1 h))

/-- The claim `m2`.
1. If all terms are `≥ 0`, there is an unordered sum if and only if the finite sums are bounded, and
   the sum is their least upper bound.
2. In general there is one if and only if the finite sums of the absolute values are bounded.
3. Then at most countably many terms are not `0`.
4. For `a 1, a 2, …` the number `s` is the unordered sum if and only if the series converges
   absolutely and has the sum `s`.
5. An absolutely convergent series has a sum, and it has the same sum in every order. -/
theorem certificate :
    (∀ (ι : Type*) (a : ι → ℝ), (∀ i, 0 ≤ a i) →
      ((∃ s, IsUnorderedSum a s) ↔ BoundedSums a) ∧
      ∀ s, IsUnorderedSum a s ↔ IsLUB (range fun E : Finset ι => ∑ i ∈ E, a i) s) ∧
    (∀ (ι : Type*) (a : ι → ℝ), (∃ s, IsUnorderedSum a s) ↔ BoundedSums fun i => |a i|) ∧
    (∀ (ι : Type*) (a : ι → ℝ), (∃ s, IsUnorderedSum a s) → {i | a i ≠ 0}.Countable) ∧
    (∀ (a : ℕ+ → ℝ) (s : ℝ), IsUnorderedSum a s ↔ ConvergesAbsolutely a ∧ IsSeriesSum a s) ∧
    ∀ a : ℕ+ → ℝ, ConvergesAbsolutely a →
      ∃ s, ∀ σ : Equiv.Perm ℕ+, IsSeriesSum (fun k => a (σ k)) s := by
  refine ⟨fun ι a h => ?_, fun ι a => sum_iff a, fun ι a => countable_support, series_iff,
    fun a ha => ?_⟩
  · simp only [iff_converges]
    exact ⟨(UnorderedSums.part_a h).1, fun s => ⟨(UnorderedSums.part_a h).2 s,
      UnorderedSums.converges_of_isLUB h⟩⟩
  · obtain ⟨s, hs⟩ := (sum_iff a).2 ((UnorderedSums.absSeries_iff a).1 ha)
    exact ⟨s, fun σ => ((series_iff _ _).1 (reorder hs σ)).2⟩

end Arche.Developments.NoFirstTerm.Claim2
