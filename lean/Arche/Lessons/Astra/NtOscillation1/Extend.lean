import Arche.Lessons.Astra.NtOscillation1.Continuation

namespace Arche.Lessons.Astra.NtOscillation1.Extend
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Shared Powers Transform Arche.Lessons.Astra.NtOscillation1.Count Landau Regular
open Arche.Lessons.Conformal
open Continuation Arche.Lessons.ExplicitFormula.Zeros

/-- A one-sided bound on the actual prime count supplies the eventual
positivity required in Landau's lemma. -/
theorem converge (K c : ℝ) (hc : c ≠ 0) (hg : ∀ᶠ u in atTop, 0 ≤ K + c*k u) :
    ∀ z : ℂ, 0 < z.re → Conv k z := by
  obtain ⟨U, J, o, h, hp, d, he⟩ := continuation
  let g (u : ℝ) := K + c * k u
  let L (z : ℂ) := (K : ℂ)/z + (c : ℂ)*J z
  have inits (z : ℂ) (hz : 1/2 < z.re) : Conv g z :=
    (affine K c k (by linarith : 0 < z.re) (initial hz).1).1
  have hL : DifferentiableOn ℂ L U := by
    exact ((differentiableOn_const _).div differentiableOn_id
      (fun z hz => nz (hp z hz))).add ((differentiableOn_const _).mul d)
  have heq (x : ℝ) (hx : 1/2 < x) : L x = laplace g x := by
    have e := (affine K c k (z := x) (by simp; linarith) (initial hx).1).2
    unfold L
    rw [he x hx]
    exact e.symm
  have hi := Landau.certificate g hg inits o h hL heq
  exact fun z hz => unaffine hc hz (hi.1 z hz)

def extended (z : ℂ) := laplace k z - laplace b z / shift z - Transform.C z

private lemma agreement {z : ℂ} (hz : 1/2 < z.re) : extended z = H (shift z) := by
  rw [extended, (initial hz).2, Q, add_sub_cancel_right]

/-- Holomorphy of the transformed prime count removes the apparent poles
of H, so the regularised zeta function is zero-free in the half-plane. -/
theorem exclude (hc : ∀ z : ℂ, 0 < z.re → Conv k z) :
    (∀ z : ℂ, 0 < z.re → R (shift z) ≠ 0) ∧
    ∀ z : ℂ, 0 < z.re → laplace k z - laplace b z / shift z = Q z := by
  let P := {z : ℂ | 0 < z.re}
  have o : IsOpen P := isOpen_lt continuous_const continuous_re
  have cp : IsPreconnected P := (convex_halfSpace_re_gt 0).isPreconnected
  have hb (z : ℂ) (h : 0 < z.re) : Conv b z := obtain_b (hc z h)
  have de : DifferentiableOn ℂ extended P := by
    intro z hz
    have h : 0 < z.re := hz
    exact (((da hc h).2.differentiableAt.sub
      ((da hb h).2.differentiableAt.div (ds z).differentiableAt (snz h))).sub
        (c_diff h)).differentiableWithinAt
  have non (z : ℂ) (hz : 0 < z.re) : R (shift z) ≠ 0 :=
    Regular.exclude (a := 1/2) (by norm_num) extended de
      (fun z h => agreement (by linarith)) (by simp; linarith)
  have dh : DifferentiableOn ℂ (fun z => H (shift z)) P := by
    intro z hz
    exact ((q_diff hz (non z hz)).sub (c_diff hz)).differentiableWithinAt.congr
      (fun w _ => by simp [Q]) (by simp [Q])
  have eq := (de.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
    (dh.analyticOnNhd o) cp (show (1:ℂ) ∈ P from by simp [P]) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1:ℂ) ∈ {z : ℂ | 1/2 < z.re} by norm_num)] with z hz using agreement hz)
  refine ⟨non, fun z hz => ?_⟩
  have e : extended z = H (shift z) := eq hz
  rw [Q, ← e, extended, sub_add_cancel]

theorem critical (hn : ∀ z : ℂ, 0 < z.re → R (shift z) ≠ 0) :
    ∀ z ∈ strip, z.re = 1/2 := by
  have left (s : ℂ) (hs : s.re < 1) (h : riemannZeta s = 0) : s.re ≤ 1/2 := by
    by_contra! h'
    have h1 : s ≠ 1 := fun e => by simp [e] at hs
    have hv := hn (s - ((1/2:ℝ):ℂ)) (by simp; linarith)
    rw [shift, sub_add_cancel, Regular.prod h1, h, mul_zero] at hv
    exact hv rfl
  rintro s ⟨hz, h0, h1⟩
  have hn' (n : ℕ) : s ≠ -↑n := fun e => by simp [e] at h0; exact (Nat.cast_nonneg n).not_gt h0
  have ha := left (1-s) (by simp; linarith) (by
    rw [riemannZeta_one_sub hn' (show s ≠ 1 by rintro rfl; simp at h1), hz, mul_zero])
  have hb := left s h1 hz
  simp at ha
  linarith
end
end Arche.Lessons.Astra.NtOscillation1.Extend
