import Arche.Lessons.Astra.GeoEight1.Inequality

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Ratio

open Complex Filter Topology Set
open scoped Real
open Arche.Lessons.Astra.GeoEight1
open Level Identities Limit Eisen
open Paths hiding U

def quotient (t : ℝ) : ℂ := phi (ray t) / psi (ray t)

/-- Identify the actual complex quotient on the positive imaginary axis.
The auxiliary ratio R is half this quotient. -/
lemma identify (t : ℝ) (ht : 0 < t) :
    psi (ray t) ≠ 0 ∧ quotient t = ↑(2 * R t) := by
  obtain ⟨u,v,w,hu,hv,hw,pu,pv,pw,_⟩ := Theta.positive ht
  have hz : ray t ∈ H := by simpa [H,ray]
  have vu : v = u + w := by
    apply ofReal_injective
    rw [ofReal_add,← hu,← hw,← hv,U_eq]
  let g := u^3 * (2*u^2+5*u*w+5*w^2)
  let d := (u*v*w)^2/256
  have pg : 0 < g := by unfold g; positivity
  have pd : 0 < d := by unfold d; positivity
  have eg : G (ray t) = ↑g := by unfold G g; rw [hu,hw]; push_cast; rfl
  have ed : delta (ray t) = ↑d := by rw [disc _ hz,hu,hv,hw]; unfold d; push_cast; rfl
  have ep : psi (ray t) = ↑(g/(2*d)) := by
    rw [psi,hu,hv,hw]
    have eq : 128*((u+v)/w^2+(u-w)/v^2) = g/(2*d) := by
      unfold d g
      field_simp
      rw [vu]
      ring
    exact_mod_cast eq
  refine ⟨by rw [ep]; exact ofReal_ne_zero.mpr (by positivity), ?_⟩
  rw [quotient, phi, ed, ep, R, eg, ← A_real t ht, ← ofReal_pow,
    ← ofReal_div, ← ofReal_div, ← ofReal_div, ofReal_re]
  apply congrArg ofReal
  field_simp

private lemma doubled (f : ℝ → ℂ) (r : ℝ → ℝ) (dec : StrictAntiOn r (Ioi 0))
    (eq : ∀ t, 0 < t → f t = ofReal (2 * r t)) :
    StrictAntiOn (fun t => (f t).re) (Ioi 0) := by
  intro s hs t ht hst
  change (f t).re < (f s).re
  rw [eq s hs, eq t ht, ofReal_re, ofReal_re]
  exact mul_lt_mul_of_pos_left (dec hs ht hst) (by norm_num)

theorem certificate :
    (∀ t : ℝ, 0 < t → psi (ray t) ≠ 0 ∧ quotient t = ↑(quotient t).re) ∧
    Tendsto quotient (𝓝[>] 0) (𝓝 ((36 : ℂ) / π^2)) ∧
    StrictAntiOn (fun t => (quotient t).re) (Ioi 0) := by
  have dec : StrictAntiOn R (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · intro t ht
      exact (Inequality.slope t ht).choose_spec.1.continuousAt.continuousWithinAt
    intro t ht
    obtain ⟨r,dr,neg⟩ := Inequality.slope t (interior_subset ht)
    rwa [dr.deriv]
  refine ⟨fun t ht => ⟨(identify t ht).1, ?_⟩, ?_, ?_⟩
  · rw [(identify t ht).2, ofReal_re]
  · have h := (continuous_ofReal.tendsto _).comp (boundary.const_mul 2)
    rw [show (36 : ℂ) / π^2 = ofReal (2 * (18 / π^2)) by push_cast; ring]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (identify t ht).2.symm
  · exact doubled quotient R dec (fun t ht => (identify t ht).2)

end Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls1.Ratio

