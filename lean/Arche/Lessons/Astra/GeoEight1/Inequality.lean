import Arche.Lessons.Astra.GeoEight1.Limit
import Arche.Lessons.Astra.GeoEight1.Theta
import Arche.Lessons.Astra.GeoEight1.Rates

noncomputable section
open Complex Filter Topology Set
open scoped Real
namespace Arche.Lessons.Astra.GeoEight1.Inequality
open Level Identities Rates Limit Eisen
open Paths hiding U
set_option maxHeartbeats 650000

lemma dG (z : ℂ) (hz : z ∈ H) (hn : U z * V z * W z ≠ 0) :
    HasDerivAt G (k * (5/6 * e2 z * G z + 5/3 * U z^3 * (U z + 2*W z) * e4 z)) z := by
  obtain ⟨du,dw⟩ := theta z hz hn
  convert (du.pow 3).mul ((((du.pow 2).const_mul 2).add ((du.const_mul 5).mul dw)).add
    ((dw.pow 2).const_mul 5)) using 1
  · rfl
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,G,four z hz]
  ring

lemma ratio (z : ℂ) (hz : z ∈ H) (hn : U z * V z * W z ≠ 0) (hg : G z ≠ 0) :
    HasDerivAt (fun y => A y ^ 2 / G y)
      (k * (15/2) * A z * U z^3 * V z^2 * W z^2 *
        (e4 z - e2 z*(U z + 2*W z)/2) / G z^2) z := by
  convert (dF z hz).div (dG z hz hn) hg using 1
  apply congrArg (fun x : ℂ => x / G z^2)
  simp only [A,G,four z hz,six z hz,U_eq]
  ring



lemma slope (t : ℝ) (ht : 0 < t) : ∃ r : ℝ, HasDerivAt R r t ∧ r < 0 := by
  obtain ⟨u,v,w,hu,hv,hw,pu,pv,pw,pj⟩ := Theta.positive ht
  have vu : v = u + w := by
    apply ofReal_injective
    rw [ofReal_add,← hu,← hw,← hv,U_eq]
  have hz : ray t ∈ H := by simpa [H,ray]
  let g := u^3 * (2*u^2+5*u*w+5*w^2)
  have eg : G (ray t) = ↑g := by unfold G g; rw [hu,hw]; push_cast; rfl
  have pg : 0 < g := by unfold g; positivity
  have hn : U (ray t) * V (ray t) * W (ray t) ≠ 0 := by
    rw [hu,hv,hw,← ofReal_mul,← ofReal_mul]
    exact ofReal_ne_zero.mpr (by positivity)
  have h := (ratio _ hz hn (by rw [eg];exact ofReal_ne_zero.mpr pg.ne')).comp (t:ℂ)
    ((hasDerivAt_id' (t:ℂ)).const_mul I)
  have hr := h.real_of_complex
  let B := u^2 + u*w + w^2 - (e2 (ray t)).re*(u+2*w)/2
  have pb : 0 < B := by
    rw [vu] at pj
    have e := e2_lt t ht
    unfold B
    nlinarith [mul_pos (show 0 < u+2*w by positivity)
      (show 0 < u+2*w-2*(e2 (ray t)).re by linarith)]
  have pa := A_pos t ht
  let r := -(2*π*(15/2)*(A (ray t)).re*u^3*v^2*w^2*B/g^2)
  refine ⟨r,?_,neg_neg_of_pos (by positivity)⟩
  have eb : e4 (ray t) - e2 (ray t)*(U (ray t)+2*W (ray t))/2 = (B:ℂ) := by
    unfold B
    rw [four _ hz,hu,hw]
    push_cast
    rw [e2_real _ ht]
  rw [eb,eg,hu,hv,hw,← A_real t ht,mul_one] at hr
  have eq : k * (15/2) * ↑(A (ray t)).re * (u:ℂ)^3 * (v:ℂ)^2 * (w:ℂ)^2 * B /
      (g:ℂ)^2 * I = (r:ℂ) := by
    unfold k r
    push_cast
    linear_combination (2*π*(15/2)*↑(A (ray t)).re*(u:ℂ)^3*(v:ℂ)^2*(w:ℂ)^2*B/(g:ℂ)^2)*I_sq
  rw [eq,ofReal_re] at hr
  exact hr

lemma decrease (R : ℝ → ℝ) (slope : ∀ t : ℝ, 0 < t → ∃ r : ℝ, HasDerivAt R r t ∧ r < 0) {b : ℝ} (lim : Tendsto R (𝓝[>] 0) (𝓝 b)) (t : ℝ) (ht : 0 < t) : R t < b := by
  have dec : StrictAntiOn R (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · intro y hy
      exact (slope y hy).choose_spec.1.continuousAt.continuousWithinAt
    intro y hy
    obtain ⟨_,d,n⟩ := slope y (interior_subset hy)
    exact d.deriv.symm ▸ n
  have hp := half_pos ht
  apply lt_of_lt_of_le (dec hp ht (half_lt_self ht))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with y hy h
  exact (dec hy hp h).le

theorem certificate (t : ℝ) (ht : 0 < t) :
    ∃ a b : ℝ, phi (ray t) = ↑a ∧ psi (ray t) = ↑b ∧ 0 < a ∧ a < 36/π^2 * b := by
  obtain ⟨u,v,w,hu,hv,hw,pu,pv,pw,_⟩ := Theta.positive ht
  have hz : ray t ∈ H := by simpa [H,ray]
  have vu : v = u + w := by
    apply ofReal_injective
    rw [ofReal_add,← hu,← hw,← hv,U_eq]
  let g := u^3 * (2*u^2+5*u*w+5*w^2)
  let d := (u*v*w)^2/256
  have pg : 0 < g := by unfold g; positivity
  have pd : 0 < d := by unfold d; positivity
  have pa := A_pos t ht
  have eg : G (ray t) = ↑g := by unfold G g; rw [hu,hw]; push_cast; rfl
  have ed : delta (ray t) = ↑d := by rw [disc _ hz,hu,hv,hw];unfold d;push_cast;rfl
  refine ⟨(A (ray t)).re^2/d,g/(2*d),?_,?_,by positivity,?_⟩
  · rw [phi,ed,ofReal_div _ d,ofReal_pow,A_real t ht]
  · rw [psi,hu,hv,hw]
    have eq : 128*((u+v)/w^2+(u-w)/v^2) = g/(2*d) := by
      unfold d g
      field_simp
      rw [vu]
      ring
    exact_mod_cast eq
  · have e := decrease R slope boundary t ht
    rw [R,eg,← A_real t ht,← ofReal_pow,← ofReal_div,ofReal_re] at e
    rw [show 36/π^2 * (g/(2*d)) = (18/π^2*g)/d by ring]
    exact (div_lt_div_iff_of_pos_right pd).mpr ((div_lt_iff₀ pg).mp e)

end Arche.Lessons.Astra.GeoEight1.Inequality
