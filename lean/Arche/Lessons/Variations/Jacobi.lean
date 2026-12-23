import Mathlib
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Jacobi

/-- ana.variations.jacobi.proof, step 1. F denotes the flux P w'. -/
theorem square {F w η : ℝ → ℝ} {t P R d v : ℝ}
    (hw : HasDerivAt w d t) (hf : HasDerivAt F (R*w t) t)
    (he : HasDerivAt η v t) (flux : F t = P*d) (pos : 0 < w t) :
    HasDerivAt (fun s => F s / w s * η s ^ 2)
      (P*v^2 + R*η t^2 - P*(v - d / w t * η t)^2) t := by
  convert (hf.div hw pos.ne').mul (he.pow 2) using 1
  simp only [Pi.pow_apply, Pi.div_apply, flux]
  field_simp
  ring

set_option maxHeartbeats 600000
/-- ana.variations.jacobi.proof, step 2. Integrate the product of u and its flux
up to a conjugate point. The extension has zero integrand to the right. -/
theorem cutoff {a b c : ℝ} (ac : a < c) (cb : c ≤ b)
    {P R u d F : ℝ → ℝ} (p : ContinuousOn P (Icc a b))
    (r : ContinuousOn R (Icc a b)) (v : ContinuousOn d (Icc a b))
    (du : ∀ t ∈ Icc a b, HasDerivAt u (d t) t)
    (df : ∀ t ∈ Icc a b, HasDerivAt F (R t * u t) t)
    (flux : ∀ t ∈ Icc a b, F t = P t * d t)
    (l : u a = 0) (z : u c = 0) :
    (∫ t in a..b, if t ≤ c then P t*d t^2 + R t*u t^2 else 0) = 0 := by
  let f := fun t => P t*d t^2 + R t*u t^2
  have cu : ContinuousOn u (Icc a b) := fun t ht => (du t ht).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc a b) := by exact (p.mul (v.pow 2)).add (r.mul (cu.pow 2))
  have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl cb
  have prod (t : ℝ) (ht : t ∈ Icc a c) :
      HasDerivAt (fun x => F x * u x) (f t) t := by
    convert (df t (sub ht)).mul (du t (sub ht)) using 1
    rw [flux t (sub ht)]
    unfold f
    ring
  have eq := integral_eq_sub_of_hasDerivAt_of_le ac.le
    (show ContinuousOn (fun x => F x * u x) (Icc a c) from
      fun t ht => (prod t ht).continuousAt.continuousWithinAt)
    (fun t ht => prod t (Ioo_subset_Icc_self ht))
    ((cf.mono sub).intervalIntegrable_of_Icc ac.le)
  rw [l,z,mul_zero,mul_zero,sub_zero] at eq
  rw [integral_of_le (ac.le.trans cb)]
  rw [integral_of_le ac.le] at eq
  have ind : (fun t => if t ≤ c then P t*d t^2 + R t*u t^2 else 0) = (Iic c).indicator f := by
    ext t; simp [indicator, f]
  rw [ind]
  rw [setIntegral_indicator measurableSet_Iic, show Ioc a b ∩ Iic c = Ioc a c by
    ext x; simp; grind]
  exact eq
end Arche.Lessons.Variations.Jacobi
