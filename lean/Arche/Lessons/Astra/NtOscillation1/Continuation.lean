import Arche.Lessons.Astra.NtOscillation1.Derivative
import Arche.Lessons.Conformal.Star

namespace Arche.Lessons.Astra.NtOscillation1.Continuation
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Powers Transform Arche.Lessons.Astra.NtOscillation1.Count Landau Regular
open Arche.Lessons.Conformal

def smooth (z : ℂ) := laplace (tilt correction) z - 2*H (2 * shift z)

private lemma hdiff {s : ℂ} (hs : s ≠ 0) (hn : R s ≠ 0) :
    DifferentiableAt ℂ H s := by
  have a := ra s trivial
  have b := a.differentiableAt
  have c := a.deriv.differentiableAt
  unfold H
  fun_prop

lemma right {s : ℂ} (h : 1 ≤ s.re) : R s ≠ 0 := by
  by_cases hs : s = 1
  · simp [R, hs]
  rw [Regular.prod hs]
  exact mul_ne_zero (sub_ne_zero.mpr hs) (riemannZeta_ne_zero_of_one_le_re h)

lemma smooth_diff {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableAt ℂ smooth z := by
  have h : 1 ≤ (2 * shift z).re := by simp; linarith
  have hh := hdiff (nz (zero_lt_one.trans_le h)) (right h)
  have hc := (da (fun _ hw => Powers.conv hw) (show -(1/6) < z.re by linarith)).2
  exact hc.differentiableAt.sub ((differentiableAt_const (2:ℂ)).mul
    (hh.comp (f := fun z => 2 * shift z) z ((differentiableAt_const (2:ℂ)).mul (ds z).differentiableAt)))

lemma c_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Transform.C z :=
  (smooth_diff hz.le).sub ((differentiableAt_const (1:ℂ)).div differentiableAt_id (nz hz))

lemma q_diff {z : ℂ} (hz : 0 < z.re) (hn : R (shift z) ≠ 0) : DifferentiableAt ℂ Q z :=
  ((hdiff (snz hz) hn).comp z (ds z).differentiableAt).add (c_diff hz)

/-- Compactness is needed only on the real segment from 0 to 1 in z.
Further to the right, the Euler product rules out zeros. -/
lemma clear :
    ∃ U : Set ℂ, IsOpen U ∧ Convex ℝ U ∧ (∀ x : ℝ, 0 < x → (x:ℂ) ∈ U) ∧
      ∀ z ∈ U, 0 < z.re ∧ R (shift z) ≠ 0 := by
  let L : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  have comp : IsCompact L := isCompact_Icc.image continuous_ofReal
  let S := {z : ℂ | R (shift z) ≠ 0}
  have o : IsOpen S := isOpen_ne_fun
    ((continuous_iff_continuousAt.mpr fun w => (ra w trivial).continuousAt).comp
      (continuous_iff_continuousAt.mpr fun w => (ds w).continuousAt)) continuous_const
  have sub : L ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    change R (shift x) ≠ 0
    simpa [shift] using regular (x+1/2) (by linarith [hx.1])
  obtain ⟨d,hd,hs⟩ := comp.exists_thickening_subset_open o sub
  refine ⟨{z : ℂ | 0 < z.re} ∩ ({z : ℂ | -d < z.im} ∩ {z : ℂ | z.im < d}),
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)),
    (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt (-d)).inter
      (convex_halfSpace_im_lt d)), fun x hx => by simp [hx, hd], ?_⟩
  rintro z ⟨hz, hl, hh⟩
  change 0 < z.re at hz
  refine ⟨hz, ?_⟩
  rcases le_total z.re 1 with h | h
  · apply hs
    refine Metric.mem_thickening_iff.mpr ⟨z.re, ⟨z.re, ⟨hz.le,h⟩, rfl⟩, ?_⟩
    rw [Complex.dist_of_re_eq (by simp), ofReal_im, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hl,hh⟩
  · exact right (by simp; linarith)
/-- Continue F by a primitive of its derivative and fix the constant at z=1. -/
theorem continuation :
    ∃ (U : Set ℂ) (J : ℂ → ℂ), IsOpen U ∧ (∀ x : ℝ, 0 < x → (x:ℂ) ∈ U) ∧
      (∀ z ∈ U, 0 < z.re) ∧ DifferentiableOn ℂ J U ∧
      ∀ x : ℝ, 1/2 < x → J x = laplace k x := by
  obtain ⟨U, o, cv, real, safe⟩ := clear
  have one : (1:ℂ) ∈ U := by simpa using real 1 one_pos
  let f (z : ℂ) := -(shift z) * Q z
  have fd : DifferentiableOn ℂ f U := fun z hz =>
    ((ds z).differentiableAt.neg.mul (q_diff (safe z hz).1 (safe z hz).2)).differentiableWithinAt
  obtain ⟨P, dp, hp⟩ := (Arche.Lessons.Conformal.Star.star o one (cv.starConvex one) fd).1
  let V := U ∩ {z : ℂ | 1/2 < z.re}
  have vo : IsOpen V := o.inter (isOpen_lt continuous_const continuous_re)
  have vc : IsPreconnected V := (cv.inter (convex_halfSpace_re_gt (1/2))).isPreconnected
  have dv (z : ℂ) (hz : z ∈ V) : HasDerivAt (fun w => F w - P w) 0 z := by
    have d := (dp.differentiableAt (o.mem_nhds hz.1)).hasDerivAt
    rw [hp z hz.1] at d
    simpa [f] using! (dF hz.2).sub d
  let J (z : ℂ) := (P z + (F 1 - P 1)) / shift z ^ 2 + Q z
  refine ⟨U,J,o,real, fun z hz => (safe z hz).1, ?_, ?_⟩
  · intro z hz
    obtain ⟨h, hn⟩ := safe z hz
    have hd := dp.differentiableAt (o.mem_nhds hz)
    exact (((hd.add_const _).div ((ds z).differentiableAt.pow 2)
      (pow_ne_zero _ (snz h))).add (q_diff h hn)).differentiableWithinAt
  intro x hx
  have hx0 : 0 < x := by linarith
  have e : F x - P x = F 1 - P 1 := vo.is_const_of_deriv_eq_zero vc
    (f := fun z => F z - P z) (fun z hz => (dv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (dv z hz).deriv) ⟨real x hx0, hx⟩ ⟨one, by change (1:ℝ)/2 < (1:ℂ).re; norm_num⟩
  have t := (initial (z := x) hx).2
  have h := snz (z := x) hx0
  unfold J
  rw [← e, add_sub_cancel, ← t, F]
  field_simp
  ring

end
end Arche.Lessons.Astra.NtOscillation1.Continuation
