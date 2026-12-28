import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `x.ana.plane.quasi-periods.solution`.
-/

namespace Arche.Lessons.Next.CxPlane.QuasiPeriods

open Complex Set

/-- `f` is holomorphic on the plane, gains `α` at each step to the right and `β` at each step
upwards. -/
def Steps (α β : ℂ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ (∀ z, f (z + 1) = f z + α) ∧ ∀ z, f (z + I) = f z + β

/-- The derivative repeats. -/
theorem deriv_periodic {f : ℂ → ℂ} {c d : ℂ} (h : ∀ z, f (z + c) = f z + d) :
    Function.Periodic (deriv f) c := by
  intro z
  rw [← deriv_comp_add_const, funext h, deriv_add_const]

/-- A continuous function that repeats at the steps `1` and `i` takes all its values on the closed
square, so it is bounded. -/
theorem bounded {g : ℂ → ℂ} (hg : Continuous g) (h₁ : Function.Periodic g 1)
    (h₂ : Function.Periodic g I) : Bornology.IsBounded (range g) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  refine (hK.image hg).isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  refine ⟨z - ⌊z.re⌋ • (1 : ℂ) - ⌊z.im⌋ • I, ?_, ?_⟩
  · rw [mem_reProdIm]
    simp only [zsmul_eq_mul, sub_re, sub_im, mul_re, mul_im, intCast_re, intCast_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  · rw [h₂.sub_zsmul_eq, h₁.sub_zsmul_eq]

/-- `x.ana.plane.quasi-periods`: the functions with steps `α` and `β` exist exactly for `β = i α`,
and they are the functions `α z + c`. -/
theorem quasiPeriods (α β : ℂ) :
    ((∃ f, Steps α β f) ↔ β = I * α) ∧
    ∀ f, Steps α β f ↔ β = I * α ∧ ∃ c : ℂ, ∀ z, f z = α * z + c := by
  have main : ∀ f, Steps α β f ↔ β = I * α ∧ ∃ c : ℂ, ∀ z, f z = α * z + c := by
    intro f
    constructor
    · rintro ⟨hf, h₁, h₂⟩
      have dd : Differentiable ℂ (deriv f) := hf.deriv
      have hb := bounded dd.continuous (deriv_periodic h₁) (deriv_periodic h₂)
      have hd : ∀ z, HasDerivAt (fun z => f z - deriv f 0 * z) 0 z := by
        intro z
        have q := (hf z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv f 0))
        rw [mul_one, dd.apply_eq_apply_of_bounded hb z 0, sub_self] at q
        exact q
      have hc : ∀ z, f z = deriv f 0 * z + f 0 := by
        intro z
        have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
          (fun z => (hd z).deriv) z 0
        linear_combination this
      have ha : deriv f 0 = α := by
        have := h₁ 0
        rw [hc (0 + 1)] at this
        linear_combination this
      have hb' : deriv f 0 * I = β := by
        have := h₂ 0
        rw [hc (0 + I)] at this
        linear_combination this
      rw [ha] at hc hb'
      exact ⟨by rw [← hb', mul_comm], f 0, hc⟩
    · rintro ⟨rfl, c, hc⟩
      obtain rfl : f = fun z => α * z + c := funext hc
      exact ⟨by fun_prop, fun z => by ring, fun z => by ring⟩
  refine ⟨⟨fun ⟨f, hf⟩ => ((main f).1 hf).1, fun h => ⟨fun z => α * z, (main _).2 ⟨h, 0, ?_⟩⟩⟩, main⟩
  simp

end Arche.Lessons.Next.CxPlane.QuasiPeriods
