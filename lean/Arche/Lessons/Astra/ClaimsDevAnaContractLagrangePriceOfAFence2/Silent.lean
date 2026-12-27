import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Silent
abbrev E := ℝ × ℝ
def g (z : E) := z.1^2+z.2^2-1
def p (z : E) := z.1*z.2

theorem certificate :
    g (1,0) = 0 ∧ fderiv ℝ g (1,0) ≠ 0 ∧
    (∀ z, g z ^ 2 = 0 ↔ g z = 0) ∧
    (∀ z, g z = 0 → fderiv ℝ (fun w => g w ^ 2) z = 0) ∧
    (∀ z w, fderiv ℝ p z w = z.2*w.1 + z.1*w.2) ∧
    p 0 = 0 ∧ fderiv ℝ p 0 = 0 ∧
    p (0,3) = 0 ∧ fderiv ℝ p (0,3) ≠ 0 := by
  have gp (z : E) := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have gq (z : E) := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have d (z : E) := (((gp z).pow 2).add ((gq z).pow 2)).sub_const 1
  have mul (z w : E) : fderiv ℝ p z w = z.2*w.1 + z.1*w.2 := by
    unfold p
    erw [((gp z).mul (gq z)).fderiv]
    simp
    <;> ring
  refine ⟨by norm_num [g],?_,by simp,?_,mul,by simp [p],?_,by simp [p],?_⟩
  · intro h
    unfold g at h
    erw [(d _).fderiv] at h
    have := DFunLike.congr_fun h ((1,0):E)
    norm_num at this
  · intro z hz
    unfold g at *
    erw [((d z).pow 2).fderiv]
    simp [Pi.add_apply,hz]
  · apply ContinuousLinearMap.ext; intro w
    simp [mul]
  · intro h
    have m := mul (0,3) (1,0)
    norm_num [h] at m
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Silent
