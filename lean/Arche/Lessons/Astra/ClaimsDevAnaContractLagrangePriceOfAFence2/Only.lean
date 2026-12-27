import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Only
abbrev E := ℝ × ℝ
def f (z : E) := z.1^3
def g (z : E) := z.2

theorem certificate :
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧
    (∀ z, fderiv ℝ g z ≠ 0) ∧
    (∀ z, (g z = 0 ∧ ∃ l : ℝ, fderiv ℝ f z = l • fderiv ℝ g z) ↔ z = 0) ∧
    (∃ z, g z = 0 ∧ f z < f 0) ∧ (∃ z, g z = 0 ∧ f 0 < f z) := by
  have a (z : E) := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have b (z : E) := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  refine ⟨by unfold f; fun_prop,by unfold g; fun_prop,?_,?_,
    ⟨(-1,0),rfl,by norm_num [f]⟩,⟨(1,0),rfl,by norm_num [f]⟩⟩
  · intro z h
    unfold g at h
    rw [(b _).fderiv] at h
    have := DFunLike.congr_fun h ((0,1):E)
    norm_num at this
  intro z
  unfold f g
  rw [((a z).pow 3).fderiv,(b z).fderiv]
  constructor
  · rintro ⟨h,l,e⟩
    have := DFunLike.congr_fun e ((1,0):E)
    norm_num at this
    exact Prod.ext this h
  · rintro rfl
    exact ⟨rfl,0,by simp⟩
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Only
