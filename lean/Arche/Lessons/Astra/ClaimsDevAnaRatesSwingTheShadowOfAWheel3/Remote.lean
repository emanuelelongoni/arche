import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Remote

open Real Set Filter
open scoped Topology
noncomputable section

def force (y : ℝ) := 1 + sin (y-1)
def stretch (w : ℝ) := if w = 0 then 0 else arcsin w + 2*π

theorem counterexample :
    ContDiff ℝ 1 force ∧ force 1 = 1 ∧ deriv force 1 = 1 ∧ stretch 0 = 0 ∧
    (∀ w ∈ Icc (-1:ℝ) 1, force (1+stretch w) = 1+w) ∧
    ¬ Tendsto (fun w => stretch w / w) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine ⟨by unfold force; fun_prop, by simp [force], ?_, by simp [stretch], ?_, ?_⟩
  · have d := (((hasDerivAt_id' (1:ℝ)).sub_const 1).sin.const_add 1).deriv
    change deriv force 1 = cos (1-1) * 1 at d
    simpa only [sub_self,cos_zero,mul_one] using d
  · intro w hw
    by_cases h : w = 0
    · simp [h,stretch,force]
    · simp [force,stretch,h,sin_add_two_pi,sin_arcsin hw.1 hw.2]
  · intro h
    have i : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have t := (h.mul i).congr' (f₂ := fun w => arcsin w + 2*π) (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hn : w ≠ 0 := ne_of_gt hw
      simp [stretch, hn])
    have e := tendsto_nhds_unique t ((continuous_arcsin.continuousAt.tendsto.comp i).add_const (2*π))
    simp at e
end

end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel3.Remote
