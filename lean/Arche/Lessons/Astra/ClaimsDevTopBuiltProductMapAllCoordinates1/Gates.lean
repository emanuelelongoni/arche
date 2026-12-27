import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopBuiltProductMapAllCoordinates1.Gates

open Set Filter Topology

theorem gates (c w : ℕ+ → ℝ) (hc : ∀ n, 0 < c n) (hw : ∀ n, 0 < w n) :
    (∀ k : ℕ+, ∃ r : ℝ, 0 < r ∧ {t : ℝ | ∀ n ≤ k, |c n * t| < w n} = Ioo (-r) r) ∧
    (∀ r : ℝ, 0 < r → IsGLB (range (fun n => w n / c n)) r →
      r ∈ range (fun n => w n / c n) → IsOpen {t : ℝ | ∀ n, |c n * t| < w n}) ∧
    (Tendsto (fun n => w n / c n) atTop (𝓝 0) →
      {t : ℝ | ∀ n, |c n * t| < w n} = {0}) := by
  have pass (t : ℝ) (n : ℕ+) : |c n * t| < w n ↔ |t| < w n / c n := by
    rw [abs_mul, abs_of_pos (hc n), lt_div_iff₀ (hc n), mul_comm]
  refine ⟨fun k => ?_, fun r _ lower attained => ?_, fun h => ?_⟩
  · obtain ⟨i, hi, least⟩ := (Finset.Iic k).exists_min_image (fun n => w n / c n)
      ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    refine ⟨w i / c i, div_pos (hw i) (hc i), ?_⟩
    ext t
    rw [mem_Ioo, ← abs_lt]
    exact ⟨fun h => (pass t i).mp (h i (Finset.mem_Iic.mp hi)),
      fun h n hn => (pass t n).mpr (h.trans_le (least n (Finset.mem_Iic.mpr hn)))⟩
  · obtain ⟨i, rfl⟩ := attained
    have eq : {t : ℝ | ∀ n, |c n * t| < w n} = Ioo (-(w i / c i)) (w i / c i) := by
      ext t
      rw [mem_Ioo, ← abs_lt]
      exact ⟨fun h => (pass t i).mp (h i),
        fun h n => (pass t n).mpr (h.trans_le (lower.1 (mem_range_self n)))⟩
    rw [eq]
    exact isOpen_Ioo
  · ext t
    rw [mem_singleton_iff]
    refine ⟨fun ht => abs_nonpos_iff.mp (ge_of_tendsto h (Eventually.of_forall
      fun n => ((pass t n).mp (ht n)).le)), ?_⟩
    rintro rfl n
    simpa using hw n

theorem not_open (w : ℕ+ → ℝ) (hw : ∀ i, 0 < w i) :
    ¬ IsOpen {x : ℕ+ → ℝ | ∀ i, |x i| < w i} := by
  intro h
  let f (n : ℕ+) (i : ℕ+) : ℝ := if n = i then w i else 0
  have hf : Tendsto f atTop (𝓝 (0 : ℕ+ → ℝ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (ite_eq_right hn.ne').symm
  have hz : (0 : ℕ+ → ℝ) ∈ {x : ℕ+ → ℝ | ∀ i, |x i| < w i} := by
    intro i
    simpa using hw i
  obtain ⟨n, hn⟩ := (hf.eventually (h.eventually_mem hz)).exists
  have bad : |f n n| < w n := hn n
  simp [f, abs_of_pos (hw n)] at bad

theorem certificate (c w : ℕ+ → ℝ) (hc : ∀ n, 0 < c n) (hw : ∀ n, 0 < w n) :
    ((∀ k : ℕ+, ∃ r : ℝ, 0 < r ∧ {t : ℝ | ∀ n ≤ k, |c n * t| < w n} = Ioo (-r) r) ∧
    (∀ r : ℝ, 0 < r → IsGLB (range (fun n => w n / c n)) r →
      r ∈ range (fun n => w n / c n) → IsOpen {t : ℝ | ∀ n, |c n * t| < w n}) ∧
    (Tendsto (fun n => w n / c n) atTop (𝓝 0) →
      {t : ℝ | ∀ n, |c n * t| < w n} = {0})) ∧
    ¬ IsOpen {x : ℕ+ → ℝ | ∀ i, |x i| < w i} :=
  ⟨gates c w hc hw, not_open w hw⟩

end Arche.Lessons.Astra.ClaimsDevTopBuiltProductMapAllCoordinates1.Gates
