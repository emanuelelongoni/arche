import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Intervals
open MeasureTheory Filter Set Topology
noncomputable section

def H (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)

def run (k : ℕ) : Set ℝ := {x | ∃ m : ℤ, x + m ∈ Ico (H (k-1)) (H k)}

def f (k : ℕ) := (run k).indicator (fun _ => (1 : ℝ))

lemma per (k : ℕ) : Function.Periodic (f k) 1 := by
  intro x
  have h : x + 1 ∈ run k ↔ x ∈ run k := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨1+m, by push_cast; rwa [← add_assoc]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m-1, by push_cast; rwa [show x + 1 + (m - 1 : ℝ) = x + m by ring]⟩
  by_cases hx : x ∈ run k
  · rw [f, indicator_of_mem (h.mpr hx), indicator_of_mem hx]
  · rw [f, indicator_of_notMem (mt h.mp hx), indicator_of_notMem hx]

lemma measurable_run (k : ℕ) : MeasurableSet (run k) := by
  simp only [run, ofPred_exists]
  exact MeasurableSet.iUnion fun m => measurableSet_Ico.preimage (by fun_prop)

lemma width {k : ℕ} (hk : 0 < k) : H k = H (k-1) + 1 / k := by
  cases k with
  | zero => omega
  | succ n => simp [H, Finset.sum_range_succ]

lemma integral_run (k : ℕ) (hk : 0 < k) (t : ℝ) :
    (∫ x in t..t+1, f k x) = 1 / k := by
  let a := H (k-1)
  have w : H k = a + 1/k := width hk
  have hb : H k ≤ a + 1 := by
    rw [w]
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast hk : (1:ℝ) ≤ k) |>.trans (by norm_num)) _
  have he : Ico a (a+1) ∩ run k = Ico a (H k) := by
    ext x
    constructor
    · rintro ⟨⟨hl,hr⟩,m,hm,hx⟩
      change a ≤ x + m at hm
      rcases lt_trichotomy m 0 with h|h|h
      · have : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      · subst m; simp_all only [Int.cast_zero,add_zero,mem_Ico,and_self]
      · have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        linarith
    · rintro ⟨hl, hr⟩
      exact ⟨⟨hl,hr.trans_le hb⟩,0, by simpa using (show x ∈ Ico a (H k) from ⟨hl,hr⟩)⟩
  rw [(per k).intervalIntegral_add_eq t a,intervalIntegral.integral_of_le (by linarith),
    ← integral_Ico_eq_integral_Ioc, f, setIntegral_indicator (measurable_run k), he]
  simp [Real.volume_real_Ico, w]

lemma often (x : ℝ) : ∃ᶠ k in atTop, x ∈ run k := by
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨m,hm⟩ := exists_int_gt (H n - x)
  have ex : ∃ k, x + m < H k :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop _)).exists
  let k := Nat.find ex
  have hi : x + m < H k := Nat.find_spec ex
  have hn : n < k := by
    by_contra! h
    have le : H k ≤ H n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (by intros; positivity)
    linarith
  exact ⟨k,hn.le,m,le_of_not_gt (Nat.find_min ex (show k-1 < k by omega)),hi⟩

lemma no_limit (x c : ℝ) : ¬ Tendsto (fun k => f k x) atTop (𝓝 c) := by
  intro h
  have hone : c = 1 := tendsto_nhds_unique_of_frequently_eq h tendsto_const_nhds
    ((often x).mono fun k hk => indicator_of_mem hk _)
  have hzero : c = 0 := by
    apply tendsto_nhds_unique_of_frequently_eq h tendsto_const_nhds
    apply ((often (x + 1/2)).and_eventually (eventually_ge_atTop 2)).mono
    rintro k ⟨⟨m,hl,hr⟩,hk⟩
    apply indicator_of_notMem
    rintro ⟨n,hl',hr'⟩
    have w := width (show 0 < k by omega)
    have hw := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ k by exact_mod_cast hk)
    rcases le_or_gt n m with he|he
    · have : (n:ℝ) ≤ m := by exact_mod_cast he
      linarith
    · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      linarith
  linarith

lemma dyadic (t : ℝ) :
    ∀ᵐ x ∂volume.restrict (Ico t (t+1)), Tendsto (fun j : ℕ => f (2^j) x) atTop (𝓝 0) := by
  let μ := volume.restrict (Ico t (t+1))
  have vol (j : ℕ) : μ (run (2^j)) = ENNReal.ofReal ((1/2 : ℝ)^j) := by
    have h := integral_run (2^j) (by positivity) t
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Ico_eq_integral_Ioc,
      f, integral_indicator (measurable_run _), setIntegral_const, smul_eq_mul, mul_one] at h
    have h' : (μ (run (2^j))).toReal = (1/2 : ℝ)^j := by
      simpa [μ,Measure.real,div_pow] using h
    rw [← h',ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hs : (∑' j : ℕ, μ (run (2^j))) ≠ ⊤ := by
    simp_rw [vol]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j : ℕ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hs] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun j hj => (indicator_of_notMem hj _).symm)

theorem certificate :
    (∀ k, Function.Periodic (f k) 1) ∧
    (∀ k : ℕ, 0 < k → ∀ t : ℝ, (∫ x in t..t+1, f k x) = 1 / k) ∧
    (∀ x c : ℝ, ¬ Tendsto (fun k => f k x) atTop (𝓝 c)) ∧
    (∀ᵐ x : ℝ, Tendsto (fun j : ℕ => f (2^j) x) atTop (𝓝 0)) := by
  refine ⟨per,integral_run,no_limit,?_⟩
  filter_upwards [ae_all_iff.mpr (fun m : ℤ =>
    (ae_restrict_iff' measurableSet_Ico).mp (dyadic m))] with x hx
  exact hx ⌊x⌋ ⟨Int.floor_le x,Int.lt_floor_add_one x⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals1.Intervals
