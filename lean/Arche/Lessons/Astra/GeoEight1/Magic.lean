import Arche.Lessons.Astra.GeoEight1.Combine
import Arche.Lessons.Astra.GeoEight1.Origin
import Arche.Lessons.Astra.GeoEight1.Signs

noncomputable section
open Complex
open scoped Real
namespace Arche.Lessons.Astra.GeoEight1.Magic
open Shared Paths Combine
open Level (phi psi)

lemma radial (x : E 8) : Paths.sq x = ↑(‖x‖^2 : ℝ) := (ofReal_pow _ _).symm

theorem certificate :
    (∀ x, (g x).im = 0) ∧ Continuous g ∧
    (∀ x, transform g x = function 1 phi x + (c:ℂ) * function (-1) psi x) ∧
    (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * Real.exp (-Real.sqrt 2 * π * ‖x‖) ∧
      ‖transform g x‖ ≤ C * Real.exp (-Real.sqrt 2 * π * ‖x‖)) ∧
    (∀ x, Real.sqrt 2 ≤ ‖x‖ → (g x).re ≤ 0) ∧
    (∀ x, (transform g x).im = 0 ∧ 0 ≤ (transform g x).re) ∧
    g 0 = ↑(8640/π : ℝ) ∧ transform g 0 = ↑(8640/π : ℝ) := by
  obtain ⟨hc,ft,hb⟩ := Combine.fourier
  obtain ⟨hm,hp,he⟩ := Origin.results
  have zero : transform g 0 = ↑(8640/π : ℝ) := by
    rw [ft]
    simp only [function,Paths.sq,norm_zero,ofReal_zero,zero_pow (by decide : 2 ≠ 0),
      hp,hm,mul_zero,add_zero]
  refine ⟨?_,hc,ft,hb,?_,?_,?_,zero⟩
  · intro x
    change (Signs.diff (Paths.sq x)).im = 0
    rw [radial]
    exact Signs.real _ (by nlinarith [sq_nonneg ‖x‖])
  · intro x hx
    change (Signs.diff (Paths.sq x)).re ≤ 0
    rw [radial]
    exact Signs.sign _ ((Real.sqrt_le_iff).mp hx).2
  · intro x
    by_cases h : x = 0
    · rw [h,zero,ofReal_im,ofReal_re]
      exact ⟨rfl,by positivity⟩
    rw [ft]
    unfold function c
    rw [radial,he _ (by positivity)]
    exact Signs.integralPos (fun t => Phi 1 phi (ray t) + (c:ℂ) * Phi (-1) psi (ray t))
      _ fun t ht => (Signs.axis t ht).2.2
  simp only [g,function,Paths.sq,norm_zero,ofReal_zero,zero_pow (by decide : 2 ≠ 0),
    hp,hm,mul_zero,sub_zero]

end Arche.Lessons.Astra.GeoEight1.Magic
