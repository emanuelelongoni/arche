import Arche.Lessons.Astra.AnaRates1.Memory

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Bounds

open Set Real Filter Arche.Lessons.Astra.AnaRates1.Memory
open scoped Topology

/-- At the initial instant only a derivative from the right is needed. -/
def Room (a : ℝ) (b x : ℝ → ℝ) : Prop :=
  0 < a ∧ ContinuousOn b (Ici 0) ∧ (∀ t ≥ 0, 5 ≤ b t ∧ b t ≤ 25) ∧ x 0 = 12 ∧
  ∀ t ≥ 0, HasDerivWithinAt x (a * (b t - x t)) (Ici 0) t

noncomputable def cold (t : ℝ) := 5 + 7 * exp (-t)

theorem certificate :
    (∀ a b x, Room a b x → ∀ t ≥ 0,
      (5 < x t ∧ x t < 25) ∧ (x t < b t → 0 < derivWithin x (Ici 0) t)) ∧
    Room 1 (fun _ => 5) cold ∧ Tendsto cold atTop (𝓝 5) ∧
    ¬ Tendsto cold atTop (𝓝 15) ∧ (∀ t ≥ 0, cold t ≤ 12 ∧ 3 ≤ |cold t - 15|) ∧
    ¬ ∃ t ≥ 0, cold t = 25 := by
  constructor
  · rintro a b x ⟨ha, cb, hb, hx, dx⟩ t ht
    have sol : Sol (Ici 0) (fun _ => a) (fun s => a * b s) x :=
      fun s hs => (dx s hs).congr_deriv (by ring)
    have eq := formula (convex_Ici 0) (mem_Ici.mpr le_rfl) cb sol (show t ∈ Ici 0 from ht)
    rw [hx] at eq
    have mono (z w c : ℝ) (h : z < w) :
        blend a 0 t z (fun _ => c) < blend a 0 t w (fun _ => c) :=
      add_lt_add_left (mul_lt_mul_of_pos_left h (exp_pos _)) _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [eq]
      exact ((fixed 0 t 5).symm.trans_lt (mono 5 12 5 (by norm_num))).trans_le
        (ordered (convex_Ici 0) (mem_Ici.mpr le_rfl) ht ht ha le_rfl continuousOn_const cb
          (fun s hs => (hb s hs).1))
    · rw [eq]
      exact (ordered (convex_Ici 0) (mem_Ici.mpr le_rfl) ht ht ha le_rfl cb continuousOn_const
        (fun s hs => (hb s hs).2)).trans_lt
          ((mono 12 25 25 (by norm_num)).trans_eq (fixed 0 t 25))
    · intro warmer
      rw [(dx t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
      exact mul_pos ha (sub_pos.mpr warmer)
  have lim : Tendsto cold atTop (𝓝 5) := by
    unfold cold
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (7:ℝ)).const_add (5:ℝ)
  have bd (t : ℝ) (ht : 0 ≤ t) : cold t ≤ 12 := by
    unfold cold
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  refine ⟨⟨by norm_num, continuousOn_const, by norm_num, by norm_num [cold], ?_⟩,
    lim, fun h => (by norm_num : (5:ℝ) ≠ 15) (tendsto_nhds_unique lim h),
    fun t ht => ⟨bd t ht, ?_⟩, ?_⟩
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' t).neg.exp.const_mul 7).const_add 5) using 1
    · rfl
    · simp [cold]
  · linarith [neg_le_abs (cold t - 15), bd t ht]
  · rintro ⟨t, ht, eq⟩
    linarith [bd t ht]

end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober2.Bounds
