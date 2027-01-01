import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Limits
open Shared Set Filter Topology
variable {n : ℕ} (c : ℝ) (p r : Fin (n+1) → ℝ)

private theorem limit {l : Filter ℝ} {x : ℝ} (hl : l ≤ 𝓝 x) (g : Fin (n+1) → ℝ)
    (hg : ∀ i, ∀ᶠ y in l, (if p i < y then r i else 0) = g i) :
    Tendsto (T c p r) l (𝓝 (c*x + ∑ i, g i)) := by
  have ht : Tendsto (fun y => ∑ i, if p i < y then r i else 0) l (𝓝 (∑ i, g i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact tendsto_const_nhds.congr' ((hg i).mono fun _ e => e.symm)
  exact ((show Tendsto (fun y => y) l (𝓝 x) from hl).const_mul c).add ht

theorem left (x : ℝ) : Tendsto (T c p r) (𝓝[<] x) (𝓝 (T c p r x)) := by
  apply limit c p r nhdsWithin_le_nhds (fun i => if p i < x then r i else 0)
  intro i
  by_cases h : p i < x
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
    simp [h, show p i < y from hy]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp [h, ((show y < x from hy).trans_le (le_of_not_gt h)).not_gt]

theorem right (x : ℝ) :
    Tendsto (T c p r) (𝓝[>] x) (𝓝 (T c p r x + jump p r x)) := by
  unfold T jump
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply limit c p r nhdsWithin_le_nhds
  intro i
  rcases lt_trichotomy (p i) x with h | h | h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp [h, h.ne, h.trans (show x < y from hy)]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp [h, show x < y from hy]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy
    simp [h.not_gt, h.ne', (show y < p i from hy).not_gt]

theorem discontinuous (hp : StrictMono p) (hr : ∀ i, 0 ≤ r i)
    (x : ℝ) (hx : x ∈ Icc 0 (p (Fin.last n))) :
    ¬ ContinuousWithinAt (T c p r) (Icc 0 (p (Fin.last n))) x ↔
      ∃ i, i < Fin.last n ∧ p i = x ∧ 0 < r i := by
  constructor
  · intro hn
    rcases hx.2.eq_or_lt with he | hl
    · have hleft := continuousWithinAt_Iio_iff_Iic.mp
        (show ContinuousWithinAt (T c p r) (Iio x) x from left c p r x)
      exact (hn (hleft.mono (fun _ hy => hy.2.trans he.ge))).elim
    by_contra! h
    have hz : jump p r x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · exact le_antisymm (h i (hp.lt_iff_lt.mp (hi.trans_lt hl)) hi) (hr i)
      · rfl
    have ha : ContinuousAt (T c p r) x := by
      refine continuousAt_iff_continuous_left'_right'.mpr ⟨left c p r x, ?_⟩
      simpa only [ContinuousWithinAt, hz, add_zero] using right c p r x
    exact hn ha.continuousWithinAt
  · rintro ⟨i, hi, rfl, hrpos⟩ h
    have hlim : Tendsto (T c p r) (𝓝[>] (p i)) (𝓝 (T c p r (p i))) := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (hp hi)]
      exact h.mono (fun _ hy => ⟨hx.1.trans hy.1.le, hy.2⟩)
    have hj : jump p r (p i) = r i := by simp [jump, hp.injective.eq_iff]
    have he := tendsto_nhds_unique hlim (right c p r (p i))
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Limits
