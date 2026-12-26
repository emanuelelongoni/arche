import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Scale
open Filter Topology Finset

def peak (x : ℕ → ℝ) (N : ℕ) :=
  (range (N+1)).sup' nonempty_range_add_one (fun i => |x i|)

lemma attain (x : ℕ → ℝ) (N : ℕ) :
    IsGreatest {y : ℝ | ∃ i ≤ N, y = |x i|} (peak x N) := by
  constructor
  · obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' (s := range (N+1)) nonempty_range_add_one (fun i => |x i|)
    exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),e⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact Finset.le_sup' (f := fun i => |x i|) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem scale (x : ℕ → ℝ) (unbounded : ∀ M : ℝ, ∃ i, M < |x i|) :
    Tendsto (peak x) atTop atTop ∧
    (∀ i : ℕ, Tendsto (fun N => x i / Real.sqrt (peak x N)) atTop (𝓝 0)) ∧
    (∀ᶠ N in atTop, IsGreatest {y : ℝ | ∃ i ≤ N, y = |x i| / Real.sqrt (peak x N)}
      (Real.sqrt (peak x N))) ∧
    Tendsto (fun N => Real.sqrt (peak x N)) atTop atTop := by
  have t : Tendsto (peak x) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨i,hi⟩ := unbounded M
    filter_upwards [eventually_ge_atTop i] with N hN
    exact hi.le.trans ((attain x N).2 ⟨i,hN,rfl⟩)
  have s := Real.tendsto_sqrt_atTop.comp t
  refine ⟨t, fun i => tendsto_const_nhds.div_atTop s, ?_, s⟩
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with N hN
  have eq : peak x N / Real.sqrt (peak x N) = Real.sqrt (peak x N) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr hN).ne',Real.mul_self_sqrt hN.le]
  constructor
  · obtain ⟨i,hi,e⟩ := (attain x N).1
    exact ⟨i,hi,eq.symm.trans (congrArg (· / Real.sqrt (peak x N)) e)⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (div_le_div_of_nonneg_right ((attain x N).2 ⟨i,hi,rfl⟩) (Real.sqrt_nonneg _)).trans_eq eq

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Scale
