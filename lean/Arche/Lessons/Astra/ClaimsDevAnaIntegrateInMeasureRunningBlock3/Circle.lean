import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Size

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Circle
open Set Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared MeasureTheory Filter Topology

private lemma series (q : ℝ) : Summable (power q) ↔ q < -1 := by
  unfold power
  simpa using (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^q) 1).trans
    Real.summable_nat_rpow

theorem circle (a q : ℝ) :
    (∀ᵐ x ∂volume, ∀ᶠ n in atTop, x ∉ block (.circle a) q n) ↔ q < -1 := by
  constructor
  · intro h
    by_contra! hq
    have big (r : ℝ) : ∃ n, r < H a q n := by
      by_contra! he
      have s : Summable (power (-1)) := by
        refine summable_of_sum_range_le (c := r-a) (fun n => (positive _ n).le) ?_
        intro n
        apply le_trans _ (le_sub_iff_add_le'.mpr (he n))
        refine Finset.sum_le_sum fun i _ => le_min ?_ ?_
        · exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by norm_num)
        · exact Real.rpow_le_rpow_of_exponent_le (by simp) hq
      exact lt_irrefl _ ((series _).mp s)
    have mono : Monotone (H a q) := by
      intro i j hij
      exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
        fun n _ _ => le_min zero_le_one (positive q n).le) _
    have sub : Ico (0:ℝ) 1 ⊆ {x | ¬ ∀ᶠ n in atTop, x ∉ block (.circle a) q n} := by
      intro x hx he
      obtain ⟨N,hN⟩ := eventually_atTop.1 he
      obtain ⟨k,hk⟩ := exists_int_gt (H a q N - x)
      have ex := big (x+k)
      let n := Nat.find ex
      have hn : x+k < H a q n := Nat.find_spec ex
      have gt : N < n := by
        by_contra! hle
        linarith [mono hle]
      apply hN (n-1) (by omega)
      exact ⟨hx,k,le_of_not_gt (Nat.find_min ex (show n-1 < n by omega)),
        by rwa [show n-1+1 = n by omega]⟩
    have hz := measure_mono_null sub (ae_iff.mp h)
    norm_num [Real.volume_Ico] at hz
  · intro hq
    apply ae_eventually_notMem
    have hw (n : ℕ) : width (.circle a) q n = power q n :=
      min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))
    have vol (n : ℕ) := (Size.size (.circle a) q n).2
    simp_rw [vol, hw]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (positive q n).le) ((series q).mpr hq)]
    exact ENNReal.ofReal_ne_top

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Circle
