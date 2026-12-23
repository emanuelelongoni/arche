import Mathlib
import Arche.Lessons.Conformal.Picard

namespace Arche.Lessons.Conformal.FixedPoints
open Set Filter
open scoped Topology
variable {f : ℂ → ℂ}

lemma quotient (d : Differentiable ℂ f) (h : ∀ z, f (f z) ≠ z) :
    ∃ c : ℂ, c ≠ 0 ∧ c ≠ 1 ∧ ∀ z, f (f z)-z = c*(f z-z) := by
  have nf (z : ℂ) : f z ≠ z := fun e => h z (by rw [e,e])
  have den (z : ℂ) := sub_ne_zero.mpr (nf z)
  let q := fun z => (f (f z)-z)/(f z-z)
  have D : Differentiable ℂ q :=
    ((d.comp d).sub differentiable_id).div (d.sub differentiable_id) den
  have nz (z : ℂ) : q z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (h z)) (den z)
  have no (z : ℂ) : q z ≠ 1 := fun e =>
    nf (f z) (sub_left_inj.mp ((div_eq_one_iff_eq (den z)).mp e))
  have eq := Picard.picard D zero_ne_one nz no
  exact ⟨q 0,nz 0,no 0,fun z => (div_eq_iff (den z)).mp (eq z)⟩

lemma productRule (d : Differentiable ℂ f) {c : ℂ}
    (eq : ∀ z, f (f z)-z = c*(f z-z)) (z : ℂ) :
    deriv f z * (deriv f (f z)-c) = 1-c := by
  have l := ((d (f z)).hasDerivAt.comp z (d z).hasDerivAt).sub (hasDerivAt_id' z)
  have r := ((d z).hasDerivAt.sub (hasDerivAt_id' z)).const_mul c
  have same : (f ∘ f - fun x => x) = fun x => c*(f x-x) := funext eq
  rw [same] at l
  linear_combination l.unique r

lemma constantSlope (d : Differentiable ℂ f) {c : ℂ} (nz : c ≠ 0) (no : c ≠ 1)
    (eq : ∀ z, f (f z)-z = c*(f z-z)) : ∃ a : ℂ, ∀ z, deriv f z = a := by
  have ne (z : ℂ) := (productRule d eq z).trans_ne (sub_ne_zero.mpr no.symm)
  have df (z : ℂ) := left_ne_zero_of_mul (ne z)
  have avoid (z : ℂ) := sub_ne_zero.mp (right_ne_zero_of_mul (ne z))
  have k := Picard.picard (d.deriv.comp d) nz.symm (fun z => df (f z)) avoid
  have A := d.differentiableOn.analyticOnNhd isOpen_univ
  have op : IsOpenMap f := by
    refine A.is_constant_or_isOpenMap.resolve_left ?_
    rintro ⟨w,hw⟩
    apply df 0
    rw [show f = fun _ => w from funext hw,deriv_const]
  have o : IsOpen (range f) := op.isOpen_range
  have localEq : deriv f =ᶠ[𝓝 (f 0)] (fun _ => deriv f (f 0)) := by
    filter_upwards [o.mem_nhds (mem_range_self (f := f) 0)] with z hz
    obtain ⟨x,rfl⟩ := hz
    exact k x
  have D := d.deriv.differentiableOn.analyticOnNhd isOpen_univ
  have ext := D.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ _) localEq
  exact ⟨deriv f (f 0),fun z => ext (mem_univ z)⟩

/-- x.ana.conformal.fixed-points.solution. The displacement quotient forces a translation. -/
theorem translation (d : Differentiable ℂ f) (h : ∀ z, f (f z) ≠ z) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ z, f z = z + b := by
  obtain ⟨c,nz,no,eq⟩ := quotient d h
  obtain ⟨a,ha⟩ := constantSlope d nz no eq
  have affine (z : ℂ) : f z = a*z + f 0 := by
    let g := fun x => f x - a*x
    have dg : Differentiable ℂ g := by unfold g; fun_prop
    have zero (x : ℂ) : deriv g x = 0 := by
      have u := ((d x).hasDerivAt.sub ((hasDerivAt_id' x).const_mul a)).deriv
      rw [ha,mul_one,sub_self] at u
      exact u
    have e := is_const_of_deriv_eq_zero dg zero z 0
    simp only [g,mul_zero,sub_zero] at e
    linear_combination e
  have nf (z : ℂ) : f z ≠ z := fun e => h z (by rw [e,e])
  have one : a = 1 := by
    by_contra ne
    apply nf (f 0/(1-a))
    rw [affine]
    field_simp [sub_ne_zero.mpr (Ne.symm ne)]
    ring
  exact ⟨f 0,nf 0,fun z => by rw [affine,one,one_mul]⟩

end Arche.Lessons.Conformal.FixedPoints

