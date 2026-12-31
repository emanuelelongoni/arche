import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Dyadic
open MeasureTheory Set Filter Topology
noncomputable section

def block (k j : ℕ) : ℝ → ℝ :=
  (Icc (j / (2:ℝ)^k) ((j+1 : ℝ) / 2^k)).indicator fun _ => 1

/-- Number the functions from one. Round k occupies positions 2^k through 2^(k+1)-1. -/
def run (n : ℕ) := block (Nat.log 2 n) (n - 2 ^ Nat.log 2 n)

theorem in_round (k j : ℕ) (hj : j < 2^k) : run (2^k + j) = block k j := by
  have h : Nat.log 2 (2^k + j) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp [run, h]

private lemma area (n : ℕ) :
    (∫ x in Icc (0:ℝ) 1, run n x) = 1 / (2:ℝ) ^ Nat.log 2 n := by
  let k := Nat.log 2 n
  let j := n - 2^k
  have hj : j < 2^k := by
    have hh := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [pow_succ] at hh
    unfold j k
    omega
  have hs : Icc (j / (2:ℝ)^k) ((j+1 : ℝ) / 2^k) ⊆ Icc (0:ℝ) 1 := by
    apply Icc_subset_Icc (by positivity)
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hj
  change (∫ x in Icc (0:ℝ) 1, block k j x) = 1 / (2:ℝ)^k
  rw [block, integral_indicator_const _ measurableSet_Icc, measureReal_def,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hs, ← measureReal_def,
    Real.volume_real_Icc_of_le (by gcongr; linarith), smul_eq_mul]
  ring

private lemma hit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ∃ j < 2^k, block k j x = 1 := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have hb := mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ (2:ℝ)^k)
  rw [one_mul] at hb
  let y := x * 2^k
  have hy : 0 ≤ y := mul_nonneg hx.1 (by positivity)
  by_cases h : ⌊y⌋₊ < 2^k
  · refine ⟨_, h, indicator_of_mem ?_ _⟩
    exact ⟨(div_le_iff₀ (by positivity)).2 (Nat.floor_le hy),
      (le_div_iff₀ (by positivity)).2 (Nat.lt_floor_add_one y).le⟩
  · refine ⟨2^k - 1, by omega, indicator_of_mem ?_ _⟩
    constructor
    · rw [div_le_iff₀ (by positivity)]
      exact (Nat.cast_le.mpr (show 2^k-1 ≤ ⌊y⌋₊ by omega)).trans (Nat.floor_le hy)
    · rw [le_div_iff₀ (by positivity), Nat.cast_sub hp, Nat.cast_one, sub_add_cancel,
        Nat.cast_pow, Nat.cast_ofNat]
      exact hb

private lemma first (x : ℝ) (hx : 0 < x) :
    Tendsto (fun k : ℕ => run (2^k) x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  have h : Tendsto (fun k : ℕ => 1 / (2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [h.eventually (gt_mem_nhds hx)] with k hk
  rw [← Nat.add_zero (2^k), in_round k 0 (by positivity)]
  exact (indicator_of_notMem (fun hx' => hk.not_ge (by simpa using hx'.2)) _).symm

theorem m1 :
    Tendsto (fun n => ∫ x in Icc (0:ℝ) 1, run n x) atTop (𝓝 0) ∧
    (∀ x ∈ Icc (0:ℝ) 1, ¬ ∃ c, Tendsto (fun n => run n x) atTop (𝓝 c)) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun k : ℕ => run (2^k) x) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, first⟩
  · have hk : Tendsto (Nat.log 2) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (2^k)] with n hn
      exact (Nat.log_pow (by decide : 1 < 2) k).symm.le.trans (Nat.log_mono_right hn)
    simp_rw [area]
    exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp hk)
  · rintro x hx ⟨c,hc⟩
    have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    choose j hj hhit using hit hx
    have hj' : Tendsto (fun k => 2^k + j k) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hp
    have hone : c = 1 := by
      apply tendsto_nhds_unique (hc.comp hj')
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => by
        simp [in_round k _ (hj k), hhit k])
    have hzero : c = 0 := by
      rcases hx.1.eq_or_lt with h|h
      · subst x
        have h1 : Tendsto (fun k : ℕ => (2:ℕ)^k + 1) atTop atTop :=
          tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) hp
        apply tendsto_nhds_unique (hc.comp h1)
        apply tendsto_const_nhds.congr'
        filter_upwards [hp.eventually (eventually_gt_atTop 1)] with k hk
        simp only [Function.comp_apply, in_round k _ hk, block]
        symm
        apply indicator_of_notMem
        intro hm
        exact (by positivity : (0:ℝ) < (↑(1:ℕ) / 2^k : ℝ)).not_ge hm.1
      · exact tendsto_nhds_unique (hc.comp hp) (first x h)
    exact one_ne_zero (hone.symm.trans hzero)

end
end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock1.Dyadic
