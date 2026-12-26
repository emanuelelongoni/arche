import Arche.Lessons.ComplexAnalysis.CauchyRiemann
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

/-!
Certificate for `x.ana.plane.one-from-each.solution`.

`D` is the disc `ball z₀ r` with `r > 0`. The functions `u` and `v` are arbitrary functions of a real
variable, of which only the values at the coordinates of points of `D` matter.
-/

namespace Arche.Lessons.Next.CxPlane.OneFromEach

open Complex Metric Set

/-- The slope of `u` at the first coordinate equals the slope of `v` at the second one, and both
derivatives exist. -/
theorem slopes {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball z₀ r)) {u v : ℝ → ℝ}
    (h : ∀ x y : ℝ, (x + y * I : ℂ) ∈ ball z₀ r → f (x + y * I) = u x + I * v y) {x y : ℝ}
    (hz : (x + y * I : ℂ) ∈ ball z₀ r) :
    ∃ s : ℝ, HasDerivAt u s x ∧ HasDerivAt v s y := by
  have d : DifferentiableAt ℂ f (x + y * I) :=
    (hf _ hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have near := isOpen_ball.mem_nhds hz
  have lx : HasDerivAt (fun t : ℝ => (t : ℂ) + y * I) 1 x :=
    ((hasDerivAt_id' (x : ℂ)).comp_ofReal).add_const _
  have ly : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
    simpa using (((hasDerivAt_id' (y : ℂ)).mul_const I).comp_ofReal).const_add (x : ℂ)
  have hr := d.restrictScalars ℝ
  have dx := hr.hasFDerivAt.comp_hasDerivAt_of_eq x lx rfl
  have dy := hr.hasFDerivAt.comp_hasDerivAt_of_eq y ly rfl
  have cr := ((ComplexAnalysis.CauchyRiemann.cauchyRiemann f _).1.1 d).2.1
  refine ⟨(fderiv ℝ f (x + y * I) 1).re, ?_, ?_⟩
  · refine (reCLM.hasFDerivAt.comp_hasDerivAt x dx).congr_of_eventuallyEq ?_
    filter_upwards [lx.continuousAt.preimage_mem_nhds near] with t ht
    simp [h t y ht]
  · rw [cr]
    refine (imCLM.hasFDerivAt.comp_hasDerivAt y dy).congr_of_eventuallyEq ?_
    filter_upwards [ly.continuousAt.preimage_mem_nhds near] with t ht
    simp [h x t ht]

/-- A real function with one slope `a` on an open interval is `a x + c` there. -/
theorem linear {u : ℝ → ℝ} {m r a : ℝ} (h : ∀ x ∈ ball m r, HasDerivAt u a x) :
    ∃ c : ℝ, ∀ x ∈ ball m r, u x = a * x + c := by
  refine ⟨u m - a * m, fun x hx => ?_⟩
  have hm : m ∈ ball m r := mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hx))
  have d : ∀ y ∈ ball m r, HasDerivAt (fun y => u y - a * y) 0 y := fun y hy => by
    have q := (h y hy).sub ((hasDerivAt_id' y).const_mul a)
    rw [mul_one, sub_self] at q
    exact q
  have := (convex_ball m r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun y => u y - a * y) (fun y hy => (d y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [fderivWithin_of_isOpen isOpen_ball hy, (d y hy).hasFDerivAt.fderiv]
      ext
      simp) hx hm
  linarith

/-- `x.ana.plane.one-from-each`: the holomorphic functions of the form `u(x) + i v(y)` on a disc are
exactly the functions `a z + b` with a real `a` and a complex `b`. -/
theorem oneFromEach (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) :
    (DifferentiableOn ℂ f (ball z₀ r) ∧ ∃ u v : ℝ → ℝ,
      ∀ x y : ℝ, (x + y * I : ℂ) ∈ ball z₀ r → f (x + y * I) = u x + I * v y) ↔
    ∃ (a : ℝ) (b : ℂ), ∀ z ∈ ball z₀ r, f z = a * z + b := by
  constructor
  · rintro ⟨hf, u, v, h⟩
    -- the points `x + i y₀` and `x₀ + i y` lie in the disc
    have mx : ∀ x ∈ ball z₀.re r, (x + z₀.im * I : ℂ) ∈ ball z₀ r := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have e : (x + z₀.im * I : ℂ) - z₀ = ((x - z₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rwa [e, norm_real]
    have my : ∀ y ∈ ball z₀.im r, (z₀.re + y * I : ℂ) ∈ ball z₀ r := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have e : (z₀.re + y * I : ℂ) - z₀ = ((y - z₀.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rwa [e, norm_mul, norm_I, mul_one, norm_real]
    obtain ⟨a, hu, hv⟩ := slopes hf h (mx z₀.re (mem_ball_self hr))
    have su : ∀ x ∈ ball z₀.re r, HasDerivAt u a x := by
      intro x hx
      obtain ⟨s, h₁, h₂⟩ := slopes hf h (mx x hx)
      rwa [← h₂.unique hv]
    have sv : ∀ y ∈ ball z₀.im r, HasDerivAt v a y := by
      intro y hy
      obtain ⟨s, h₁, h₂⟩ := slopes hf h (my y hy)
      rwa [← h₁.unique hu]
    obtain ⟨c, hc⟩ := linear su
    obtain ⟨d, hd⟩ := linear sv
    refine ⟨a, c + I * d, fun z hz => ?_⟩
    rw [mem_ball, dist_eq_norm] at hz
    have hx : z.re ∈ ball z₀.re r := by
      rw [mem_ball, Real.dist_eq, ← sub_re]
      exact (abs_re_le_norm _).trans_lt hz
    have hy : z.im ∈ ball z₀.im r := by
      rw [mem_ball, Real.dist_eq, ← sub_im]
      exact (abs_im_le_norm _).trans_lt hz
    have e := h z.re z.im (by rwa [re_add_im, mem_ball, dist_eq_norm])
    rw [re_add_im, hc _ hx, hd _ hy] at e
    rw [e]
    conv_rhs => rw [← re_add_im z]
    push_cast
    ring
  · rintro ⟨a, b, h⟩
    refine ⟨?_, fun x => a * x + b.re, fun y => a * y + b.im, fun x y hz => ?_⟩
    · have d : Differentiable ℂ fun z : ℂ => (a : ℂ) * z + b := by fun_prop
      exact d.differentiableOn.congr h
    · rw [h _ hz]
      apply Complex.ext <;> simp

end Arche.Lessons.Next.CxPlane.OneFromEach
