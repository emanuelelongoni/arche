import Arche.Lessons.Forms.Winding
open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Exact

open Arche.Lessons.Forms.Winding
def form (p q : ℂ → ℝ) : Form := fun z => iso (p z • reCLM + q z • imCLM)
lemma coordinates (p q : ℂ → ℝ) (z v : ℂ) :
    atV (form p q) z v = p z * v.re + q z * v.im := rfl

theorem certificate (p q : ℂ → ℝ) (hp : ∀ z ≠ 0, ContDiffAt ℝ ∞ p z)
    (hq : ∀ z ≠ 0, ContDiffAt ℝ ∞ q z)
    (h : ∀ z ≠ 0, fderiv ℝ q z 1 = fderiv ℝ p z I)
    (zero : period (form p q) = 0) :
    ∃ f : ℂ → ℝ, (∀ z ≠ 0, ContDiffAt ℝ ∞ f z) ∧
      ∀ z ≠ 0, ∀ v, fderiv ℝ f z v = p z * v.re + q z * v.im := by
  have sm (z : ℂ) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (form p q) z :=
    iso.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z
      (((hp z hz).smul contDiffAt_const).add ((hq z hz).smul contDiffAt_const))
  have cl (z : ℂ) (hz : z ≠ 0) : extDeriv (form p q) z = 0 := by
    ext v
    rw [extDeriv_apply ((sm z hz).differentiableAt (by simp)), Fin.sum_univ_two]
    have e (u : Fin 1 → ℂ) (x : ℂ) :
        fderiv ℝ (fun y => form p q y u) z x =
        x.re * fderiv ℝ p z 1 * (u 0).re + x.im * fderiv ℝ p z I * (u 0).re +
        (x.re * fderiv ℝ q z 1 * (u 0).im + x.im * fderiv ℝ q z I * (u 0).im) := by
      change fderiv ℝ (fun y => p y * (u 0).re + q y * (u 0).im) z x = _
      have dp := ((hp z hz).differentiableAt (by simp)).hasFDerivAt
      have dq := ((hq z hz).differentiableAt (by simp)).hasFDerivAt
      have ex : x = x.re • (1:ℂ) + x.im • I := by simp [Complex.real_smul]
      erw [((dp.mul_const (u 0).re).add (dq.mul_const (u 0).im)).fderiv]
      conv_lhs => arg 2; rw [ex]
      simp only [map_add,map_smul,smul_eq_mul]
      simp
      ring
    rw [e,e]
    simp [Fin.removeNth,h z hz]
    ring
  obtain ⟨f,hf,df⟩ := (classification _ sm cl 0).mpr zero.symm
  exact ⟨f,hf,fun z hz v => by simpa [coordinates] using df z hz v⟩
end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Exact
