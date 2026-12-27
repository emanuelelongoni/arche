import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Radius
open Real Filter Topology
noncomputable section
def k (n : ℕ) : ℝ := ((n : ℝ) - 1)/2
def alpha (n : ℕ) : ℝ := -(k n * (k n-1))
abbrev Wave := ℝ → ℝ → ℝ
def w (n : ℕ) (m : Wave) (r t : ℝ) := r ^ k n * m r t
def dr (m : Wave) (r t : ℝ) := deriv (fun x => m x t) r
def drr (m : Wave) (r t : ℝ) := deriv (fun x => dr m x t) r
def dtt (m : Wave) (r t : ℝ) := deriv (deriv (m r)) t

lemma product (f : ℝ → ℝ) (r a : ℝ) (hr : 0 < r)
    (hd : ∀ᶠ x in 𝓝 r, DifferentiableAt ℝ f x)
    (hdd : DifferentiableAt ℝ (deriv f) r) :
    HasDerivAt (deriv (fun x => x^a * f x))
      (r^a * (deriv (deriv f) r + 2*a/r*deriv f r + a*(a-1)/r^2*f r)) r := by
  have df := hd.self_of_nhds.hasDerivAt
  have dp (b : ℝ) := Real.hasDerivAt_rpow_const (p := b) (Or.inl hr.ne')
  have d := (((dp (a-1)).const_mul a).mul df).add ((dp a).mul hdd.hasDerivAt)
  have e : deriv (fun x => x^a * f x) =ᶠ[𝓝 r]
      (fun x => a*x^(a-1)*f x) + (fun x => x^a*deriv f x) := by
    filter_upwards [hd, lt_mem_nhds hr] with x hx hpos
    exact ((Real.hasDerivAt_rpow_const (p := a) (Or.inl (ne_of_gt hpos))).mul
      hx.hasDerivAt).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert d using 1
  simp only [Real.rpow_sub_one hr.ne']
  field_simp
  ring

theorem what_is_in_the_way :
    (∀ (n : ℕ) (m : Wave) (r t : ℝ), 0 < r →
      (∀ᶠ x in 𝓝 r, DifferentiableAt ℝ (fun z => m z t) x) →
      DifferentiableAt ℝ (fun x => dr m x t) r →
      DifferentiableAt ℝ (m r) t → DifferentiableAt ℝ (deriv (m r)) t →
      drr m r t + ((n:ℝ)-1)/r * dr m r t = dtt m r t →
      drr (w n m) r t = r^k n * (drr m r t + 2*k n/r * dr m r t +
        k n*(k n-1)/r^2 * m r t) ∧
      dtt (w n m) r t = drr (w n m) r t + alpha n / r^2 * w n m r t) ∧
    alpha 2 = 1/4 ∧ alpha 3 = 0 ∧ alpha 5 = -2 := by
  refine ⟨?_,by norm_num [alpha,k],by norm_num [alpha,k],by norm_num [alpha,k]⟩
  intro n m r t hr hd hdd _ hdt eq
  have rr := (product (fun x => m x t) r (k n) hr hd hdd).deriv
  refine ⟨rr,?_⟩
  have tt : dtt (w n m) r t = r^k n * dtt m r t := by
    unfold dtt w
    rw [show deriv (fun s => r^k n * m r s) = fun s => r^k n * deriv (m r) s from
      funext fun _ => deriv_const_mul_field _]
    exact (hdt.hasDerivAt.const_mul _).deriv
  rw [tt,← eq]
  change drr (w n m) r t = _ at rr
  rw [rr]
  unfold w alpha k drr dr
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Radius
