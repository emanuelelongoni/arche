import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Reciprocal
open Filter Topology

noncomputable def seq (n : ℕ) : ℝ := if Odd n then n else 1 / (n : ℝ)

theorem reciprocal : (∀ x : ℝ, MapClusterPt x atTop seq ↔ x = 0) ∧
    ¬ ∃ x : ℝ, Tendsto seq atTop (𝓝 x) := by
  have inv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  constructor
  · intro x
    rw [mapClusterPt_iff_frequently]
    constructor
    · intro h
      by_contra hx
      obtain ⟨U, V, hU, hV, hd⟩ := t2_separation hx
      have hfreq := h (U ∩ Set.Iio (x+1)) (inter_mem (hU.mem_nhds hd.1) (gt_mem_nhds (by linarith)))
      obtain ⟨n, ⟨hn, hlt⟩, hv, hg⟩ := (hfreq.and_eventually
        ((inv.eventually (hV.mem_nhds hd.2.1)).and
          ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x+1))))).exists
      by_cases ho : Odd n
      · exact (not_lt.mpr hg) (by simpa [seq, ho, Set.mem_Iio] using hlt)
      · exact Set.disjoint_left.mp hd.2.2 (by simpa [seq, ho] using hn) hv
    · rintro rfl U hU
      rw [frequently_atTop]
      intro N
      obtain ⟨M, hM⟩ := eventually_atTop.1 (inv.eventually hU)
      refine ⟨2*(M+N), by omega, ?_⟩
      have hn : ¬ Odd (2*(M+N)) := by rintro ⟨k,hk⟩; omega
      simpa [seq,hn] using hM (2*(M+N)) (by omega)
  · rintro ⟨x,h⟩
    obtain ⟨n,hg⟩ :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x+1))).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show x < x+1 by linarith)))
    specialize hN (2*(N+n)+1) (by omega)
    have ho : Odd (2*(N+n)+1) := ⟨_,rfl⟩
    simp [seq,ho] at hN
    change x+1 ≤ (n : ℝ) at hg
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n]

end Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Reciprocal
