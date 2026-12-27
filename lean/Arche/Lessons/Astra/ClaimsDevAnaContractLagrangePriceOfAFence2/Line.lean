import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Line
abbrev E := ℝ × ℝ
def f (z : E) := 3*z.1+4*z.2
def g (z : E) := z.1^2+z.2^2-25

theorem certificate :
    g (3,4) = 0 ∧ f (3,4) = 25 ∧ g (-3,-4) = 0 ∧ f (-3,-4) = -25 ∧
    (∀ z, g z = 0 → -25 ≤ f z ∧ f z ≤ 25 ∧ (f z = 25 → z = (3,4))) ∧
    (∀ l : ℝ, fderiv ℝ f (3,4) = l • fderiv ℝ g (3,4) ↔ l = 1/2) ∧
    (∀ z, g z = 0 → ((∃ l : ℝ, fderiv ℝ f z = l • fderiv ℝ g z) ↔
      z = (3,4) ∨ z = (-3,-4))) := by
  have a (z : E) := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have b (z : E) := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have eq (z : E) (l : ℝ) : fderiv ℝ f z = l • fderiv ℝ g z ↔
      3 = l*(2*z.1) ∧ 4 = l*(2*z.2) := by
    unfold f g
    erw [(((a z).const_mul 3).add ((b z).const_mul 4)).fderiv,
      ((((a z).pow 2).add ((b z).pow 2)).sub_const 25).fderiv]
    constructor
    · intro h
      constructor
      · simpa [two_mul] using DFunLike.congr_fun h ((1,0):E)
      · simpa [two_mul] using DFunLike.congr_fun h ((0,1):E)
    · rintro ⟨h,k⟩
      apply ContinuousLinearMap.ext; intro w
      simp
      <;> linear_combination w.1*h + w.2*k
  refine ⟨by norm_num [g],by norm_num [f],by norm_num [g],by norm_num [f],?_,?_,?_⟩
  · rintro ⟨x,y⟩ e
    simp only [f,g] at *
    have h := sq_nonneg (4*x-3*y)
    refine ⟨by nlinarith,by nlinarith,?_⟩
    intro p
    have r : 4*x=3*y := by nlinarith
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
  · intro l
    rw [eq]
    norm_num
    constructor
    · rintro ⟨h,_⟩; linarith
    · rintro rfl; norm_num
  · rintro ⟨x,y⟩ e
    simp only [eq,g] at *
    constructor
    · rintro ⟨l,h,k⟩
      have ne : l ≠ 0 := by intro q; subst l; norm_num at h
      have r : 4*x=3*y := mul_left_cancel₀ ne (by linarith)
      have c : (x-3)*(x+3) = 0 := by nlinarith [congrArg (fun a : ℝ => a^2) r]
      rcases mul_eq_zero.mp c with d|d
      · left; congr 1 <;> linarith
      · right; congr 1 <;> linarith
    · rintro (e|e) <;> simp only [Prod.mk.injEq] at e <;> rcases e with ⟨rfl,rfl⟩
      · exact ⟨1/2,by norm_num⟩
      · exact ⟨-1/2,by norm_num⟩
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Line
