import Arche.Lessons.Astra.NtModularForms1.Identify
import Arche.Lessons.Astra.NtModularForms1.Shared
import Arche.Lessons.Astra.NtModularForms1.Ramanujan

namespace Arche.Lessons.Astra.NtModularForms1.Derivatives
open Shared Ramanujan
open UpperHalfPlane hiding I
open ModularForm Filter EisensteinSeries Derivative
open scoped Manifold Topology
open Arche.Lessons.ModularForms
noncomputable section

local notation "Δ" => ModularForm.discriminant
private abbrev A (z : ℍ) := U z
private abbrev B (z : ℍ) := V z
private abbrev C (z : ℍ) := W z

private lemma md {f : ℂ → ℂ} (h : DifferentiableOn ℂ f HalfPlane.HP) :
    MDiff (fun z : ℍ => f z) := by
  intro z
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  apply (h.differentiableAt (HalfPlane.HP_open.mem_nhds z.im_pos)).congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  simp [ofComplex_apply_of_im_pos hw]

private lemma ma : MDiff A := md holU
private lemma mb : MDiff B := md holV
private lemma mc : MDiff C := md holW

/-- Differentiate the two polynomial identities before solving for the derivatives. -/
private lemma deltaSlope (eq : ∀ z, Δ z = (A z * B z * C z)^2/256) (z : ℍ) :
    2 * ((D A z * B z + A z * D B z) * C z + A z * B z * D C z) =
      E2 z * (A z * B z * C z) := by
  have prod : Δ = (256⁻¹ : ℂ) • (A * B * C)^2 := by
    funext w
    simp only [eq, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.mul_apply]
    ring
  have nz : A z * B z * C z ≠ 0 := by
    intro e
    apply Delta.cusp.1 z
    rw [eq,e]
    norm_num
  have d := dDelta z
  have hm := (ma.mul mb).mul mc
  rw [eq, prod, normalizedDerivOfComplex_smul _ _ (hm.pow 2),
    normalizedDerivOfComplex_pow _ _ hm, normalizedDerivOfComplex_mul _ _ (ma.mul mb) mc,
    normalizedDerivOfComplex_mul _ _ ma mb] at d
  norm_num [Pi.mul_apply, Pi.smul_apply, Pi.add_apply] at d
  apply mul_left_cancel₀ nz
  linear_combination 256 * d

private lemma fourthSlope (eq : ∀ z, E₄ z = A z ^ 2 + A z * C z + C z ^ 2) (z : ℍ) :
    (2 * A z + C z) * D A z + (A z + 2 * C z) * D C z =
      (E2 z * (A z ^ 2 + A z * C z + C z ^ 2) - E₆ z) / 3 := by
  have form : ⇑E₄ = A ^ 2 + A * C + C ^ 2 := funext eq
  have d := dE4 z
  rw [eq, form, normalizedDerivOfComplex_add _ _ ((ma.pow 2).add (ma.mul mc)) (mc.pow 2),
    normalizedDerivOfComplex_add _ _ (ma.pow 2) (ma.mul mc),
    normalizedDerivOfComplex_mul _ _ ma mc, normalizedDerivOfComplex_pow _ _ ma,
    normalizedDerivOfComplex_pow _ _ mc] at d
  norm_num [Pi.mul_apply, Pi.pow_apply, Pi.add_apply] at d
  linear_combination d

private def u (z : ℍ) := D A z - E2 z * A z / 6
private def w (z : ℍ) := D C z - E2 z * C z / 6

private lemma linearSystem
    (delta : ∀ z, Δ z = (A z * B z * C z)^2/256)
    (four : ∀ z, E₄ z = A z ^ 2 + A z * C z + C z ^ 2)
    (six : ∀ z, E₆ z = (A z+B z)*(B z+C z)*(C z-A z)/2) (z : ℍ) :
    C z * ((2*A z+C z)*u z) + A z * ((A z+2*C z)*w z) = 0 ∧
    (2*A z+C z)*u z + (A z+2*C z)*w z =
      -(2*A z+C z)*(A z+2*C z)*(C z-A z)/6 := by
  have hB : B = A + C := funext fun t => V_eq t
  have d := deltaSlope delta z
  have e := fourthSlope four z
  rw [hB, normalizedDerivOfComplex_add _ _ ma mc, Pi.add_apply, Pi.add_apply] at d
  rw [six, hB, Pi.add_apply] at e
  unfold u w
  constructor
  · linear_combination d / 2
  · linear_combination e

/-- The extra factors used in elimination are exactly the three factors of E₆. -/
private lemma solve (a b r s : ℂ) (ne : (a+(a+b))*((a+b)+b)*(b-a)/2 ≠ 0)
    (h : b * ((2*a+b)*r) + a * ((a+2*b)*s) = 0)
    (k : (2*a+b)*r + (a+2*b)*s = -(2*a+b)*(a+2*b)*(b-a)/6) :
    r = a*(a+2*b)/6 ∧ s = -b*(2*a+b)/6 := by
  have nz : (2*a+b)*(a+2*b)*(b-a) ≠ 0 := by
    intro zero
    apply ne
    linear_combination zero / 2
  simp only [mul_ne_zero_iff] at nz
  obtain ⟨⟨p,q⟩,l⟩ := nz
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero l p)
    linear_combination h - a*k
  · apply mul_left_cancel₀ (mul_ne_zero l q)
    linear_combination b*k - h

/-- At every point the zeros of E₆ are absent in a punctured neighbourhood. -/
private lemma isolated (z : ℍ) :
    ∀ᶠ t in 𝓝[≠] (z : ℂ), E₆ (ofComplex t) ≠ 0 := by
  have an := (UpperHalfPlane.mdifferentiable_iff.mp E₆.holo').analyticOnNhd isOpen_upperHalfPlaneSet
  apply (an z z.im_pos).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro zero
  have e := an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
    (convex_halfSpace_im_gt 0).isPreconnected z.im_pos zero ρ.coe_im_pos
  exact Structure.rho.2 (by simpa using e)

private lemma extend {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (eq : ∀ z : ℍ, E₆ z ≠ 0 → f z = g z) (z : ℍ) : f z = g z := by
  have cont {h : ℍ → ℂ} (hh : MDiff h) :
      Tendsto (h ∘ ofComplex) (𝓝[≠] (z : ℂ)) (𝓝 (h z)) := by
    simpa only [ContinuousWithinAt, Function.comp_apply, ofComplex_apply] using
      (UpperHalfPlane.mdifferentiableAt_iff.mp (hh z)).continuousAt.continuousWithinAt
        (s := { (z : ℂ) }ᶜ)
  exact tendsto_nhds_unique_of_eventuallyEq (cont hf) (cont hg)
    ((isolated z).mono fun t ht => eq _ ht)

def PartC : Prop :=
  ∀ z : ℍ,
    D (fun t : ℍ => U t) z = E2 z * U z / 6 + U z * (U z + 2 * W z) / 6 ∧
    D (fun t : ℍ => W t) z = E2 z * W z / 6 - W z * (2 * U z + W z) / 6

private theorem levelTwo
    (delta : ∀ z, Δ z = (A z * B z * C z)^2/256)
    (four : ∀ z, E₄ z = A z ^ 2 + A z * C z + C z ^ 2)
    (six : ∀ z, E₆ z = (A z+B z)*(B z+C z)*(C z-A z)/2) : PartC := by
  let rhsA (z : ℍ) := E2 z * A z / 6 + A z * (A z + 2*C z) / 6
  let rhsC (z : ℍ) := E2 z * C z / 6 - C z * (2*A z + C z) / 6
  have good (t : ℍ) (nt : E₆ t ≠ 0) : D A t = rhsA t ∧ D C t = rhsC t := by
    obtain ⟨h,k⟩ := linearSystem delta four six t
    have e : B t = A t + C t := V_eq t
    rw [six,e] at nt
    obtain ⟨a,b⟩ := solve _ _ _ _ nt h k
    unfold u at a
    unfold w at b
    constructor
    · unfold rhsA; linear_combination a
    · unfold rhsC; linear_combination b
  have smooth : MDiff rhsA ∧ MDiff rhsC := by
    constructor <;> intro t <;> apply UpperHalfPlane.mdifferentiableAt_iff.mpr
    all_goals
      have ha := UpperHalfPlane.mdifferentiableAt_iff.mp (ma t)
      have hc := UpperHalfPlane.mdifferentiableAt_iff.mp (mc t)
      have he := UpperHalfPlane.mdifferentiableAt_iff.mp (E2_mdifferentiable t)
      simp only [Function.comp_def, rhsA, rhsC] at ha hc he ⊢
      fun_prop
  intro t
  exact ⟨extend (normalizedDerivOfComplex_mdifferentiable ma) smooth.1
    (fun z hz => (good z hz).1) t,
    extend (normalizedDerivOfComplex_mdifferentiable mc) smooth.2
    (fun z hz => (good z hz).2) t⟩

theorem partC : PartC := levelTwo (fun z => (Identify.identities z).2.2)
  (fun z => (Identify.identities z).1) (fun z => (Identify.identities z).2.1)

open Complex in
theorem exponential (n : ℤ) (z : ℍ) :
    D (fun t : ℍ => exp (2 * Real.pi * I * n * t)) z =
      n * exp (2 * Real.pi * I * n * z) := by
  let c : ℂ := 2 * Real.pi * I * n
  have e : (fun t : ℍ => exp (c * t)) ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun t => exp (c * t) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with t ht
    simp [ofComplex_apply_of_im_pos ht]
  rw [normalizedDerivOfComplex, e.deriv_eq, ((hasDerivAt_id' (z : ℂ)).const_mul c).cexp.deriv]
  unfold c
  field_simp

/-- nt.modforms.derivatives.proof. The normalized derivative on Fourier monomials,
the weight correction, the four Ramanujan identities and the two level-two derivatives. -/
theorem certificate :
    (∀ (n : ℤ) (z : ℍ), D (fun t : ℍ => Complex.exp (2 * Real.pi * Complex.I * n * t)) z =
      n * Complex.exp (2 * Real.pi * Complex.I * n * z)) ∧ PartA ∧ PartB ∧ PartC :=
  ⟨exponential, partA, partB, partC⟩

end
end Arche.Lessons.Astra.NtModularForms1.Derivatives
