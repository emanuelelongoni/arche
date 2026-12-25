import Arche.Lessons.ComplexAnalysis.Schwarz

set_option autoImplicit false

/-!
Certificate for `x.ana.plane.two-fixed-points.solution`.

`D` is the open unit disc `ball 0 1` and `phi a z = (z - a) / (1 - ā z)`, both from the certificate
of Schwarz's lemma.
-/

namespace Arche.Lessons.Next.CxPlane.TwoFixedPoints

open Metric Set
open Arche.Lessons.ComplexAnalysis.Schwarz

/-- `x.ana.plane.two-fixed-points`: a holomorphic map of the open unit disc into itself with two
different fixed points is the identity on the disc. -/
theorem twoFixedPoints (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (a b : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
    (hb : b ∈ ball (0 : ℂ) 1) (hab : a ≠ b) (fa : f a = a) (fb : f b = b) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = z := by
  -- the symmetry `φ` with its inverse `ψ`
  obtain ⟨dφ, mφ, ψ, dψ, mψ, left, right⟩ : Sym (phi a) :=
    classification.2 ⟨a, ha, 1, norm_one, fun z _ => (one_mul _).symm⟩
  have φa : phi a a = 0 := by rw [phi, sub_self, zero_div]
  have ψ0 : ψ 0 = a := φa ▸ left ha
  have ψφb : ψ (phi a b) = b := left hb
  -- `g = φ ∘ f ∘ φ⁻¹` keeps the centre
  have dg : DifferentiableOn ℂ (phi a ∘ f ∘ ψ) D := dφ.comp (hf.comp dψ mψ) (hm.comp mψ)
  have mg : MapsTo (phi a ∘ f ∘ ψ) D D := mφ.comp (hm.comp mψ)
  have g0 : (phi a ∘ f ∘ ψ) 0 = 0 := by simp only [Function.comp_apply, ψ0, fa, φa]
  have gw : (phi a ∘ f ∘ ψ) (phi a b) = phi a b := by simp only [Function.comp_apply, ψφb, fb]
  have w0 : phi a b ≠ 0 := by
    intro h
    rw [h, ψ0] at ψφb
    exact hab ψφb
  -- equality in Schwarz's lemma at `w = φ(b)`
  obtain ⟨c, -, hc⟩ := (schwarz dg mg g0).2.2 (Or.inl ⟨phi a b, mφ hb, w0, by rw [gw]⟩)
  have c1 : c = 1 := by
    have := hc _ (mφ hb)
    rw [gw] at this
    exact mul_right_cancel₀ w0 (by rw [← this, one_mul])
  intro z hz
  have h := hc _ (mφ hz)
  have e : ψ (phi a z) = z := left hz
  rw [c1, one_mul] at h
  simp only [Function.comp_apply, e] at h
  exact left.injOn (hm hz) hz h

end Arche.Lessons.Next.CxPlane.TwoFixedPoints
