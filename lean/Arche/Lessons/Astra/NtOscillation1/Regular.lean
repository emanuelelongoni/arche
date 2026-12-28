import Arche.Lessons.ExplicitFormula.Growth
namespace Arche.Lessons.Astra.NtOscillation1.Regular
noncomputable section
open MeasureTheory Set Filter Topology Complex
open Arche.Lessons.AnalyticPrimes.ZetaStrip
open Arche.Lessons.ExplicitFormula.Growth

def R (s : ℂ) := s - (s-1) * (1/2 + s * Phi s)
lemma ra : AnalyticOnNhd ℂ R univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  apply Differentiable.differentiableOn
  unfold R
  have := phiDiff
  fun_prop
lemma prod {s} (hs : s ≠ 1) : R s = (s-1)*riemannZeta s := by
  rw [zetaEq hs, Z, R]
  have := sub_ne_zero.mpr hs
  field_simp
  ring

lemma regular (x : ℝ) (hx : 0 < x) : R x ≠ 0 := by
  rcases lt_trichotomy x 1 with h|rfl|h
  · let F : ℂ → ℂ := fun s => s - (s-1) * (s * J s)
    have ha : AnalyticOnNhd ℂ F {s | 0 < s.re} := by
      refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) (isOpen_lt continuous_const continuous_re)
      have hj := Arche.Lessons.AnalyticPrimes.ZetaStrip.holo (s := s) hs
      apply DifferentiableAt.differentiableWithinAt
      unfold F
      fun_prop
    have he : R =ᶠ[𝓝 (2:ℂ)] F := by
      filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds
        (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s (hs : 1 < s.re)
      have h1 : s ≠ 1 := fun e => by simp [e] at hs
      rw [prod h1, formula hs]
      unfold F
      have := sub_ne_zero.mpr h1
      field_simp
    have e := (ra.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq ha
      (convex_halfSpace_re_gt 0).isPreconnected (by simp) he
    have hj : 0 ≤ (J x).re := by
      change 0 ≤ RCLike.re (∫ t in Ioi (1:ℝ), K x t)
      rw [← integral_re (converges (s := (x:ℂ)) hx)]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      change 0 ≤ (K x t).re
      have ht0 : 0 ≤ t := by linarith
      rw [K,show -(x:ℂ)-1 = ↑(-x-1 : ℝ) by push_cast; rfl, ← ofReal_cpow ht0,
        ← ofReal_mul,ofReal_re]
      exact mul_nonneg (Int.fract_nonneg _) (Real.rpow_nonneg ht0 _)
    rw [e (show (x:ℂ) ∈ {s : ℂ | 0 < s.re} from hx)]
    intro heq
    have hr := congrArg Complex.re heq
    simp [F] at hr
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (mul_nonneg hx.le hj)]
  · simp [R]
  · have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast h.ne'
    rw [prod h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_lt_re h)

def H (s : ℂ) := -(deriv R s / R s + 1) / s
lemma eqH {s : ℂ} (hs : 1 < s.re) :
    H s = -deriv riemannZeta s / (s * riemannZeta s) - 1 / (s-1) := by
  have h1 : s ≠ 1 := fun e => by simp [e] at hs
  have h0 : s ≠ 0 := fun e => by norm_num [e] at hs
  have hn := riemannZeta_ne_zero_of_one_lt_re hs
  have he : R =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z :=
    (eventually_ne_nhds h1).mono fun _ h => prod h
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt
  rw [H,he.deriv_eq,prod h1]
  erw [hd.deriv]
  have := sub_ne_zero.mpr h1
  field_simp
  ring

theorem exclude {a : ℝ} (ha : a < 1) (F : ℂ → ℂ)
    (hf : DifferentiableOn ℂ F {z | 0 < z.re})
    (he : ∀ z : ℂ, 1-a < z.re → F z = H (z+a))
    {s : ℂ} (hs : a < s.re) : R s ≠ 0 := by
  let U := {z : ℂ | a < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_re_gt a).isPreconnected
  have h2 : (2:ℂ) ∈ U := by change a < (2:ℂ).re; norm_num; linarith
  let G := fun z : ℂ => -(z * F (z-a)) - 1
  have hg : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have h0 : 0 < (z-a).re := by simpa using (sub_pos.mpr (show a < z.re from hz))
    have hd := hf.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds (show z-a ∈ {w : ℂ | 0 < w.re} from h0))
    apply DifferentiableAt.differentiableWithinAt
    unfold G
    fun_prop
  have hu : AnalyticOnNhd ℂ R U := ra.mono (subset_univ _)
  have heq : EqOn (deriv R) (G * R) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hu z hz).deriv) (fun z hz => (hg z hz).mul (hu z hz)) hc h2 ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with z (hz : 1 < z.re)
    have h1 : z ≠ 1 := fun e => by simp [e] at hz
    have h0 : z ≠ 0 := fun e => by norm_num [e] at hz
    have hr : R z ≠ 0 := by
      rw [prod h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_lt_re hz)
    rw [Pi.mul_apply]
    unfold G
    rw [he _ (by simp [hz]), sub_add_cancel,H]
    field_simp
    ring
  intro hz
  have hm : analyticOrderAt R s ≠ ⊤ := by
    intro ht
    have eq := hu.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0)
      (fun _ _ => analyticAt_const) hc (show s ∈ U from hs) (analyticOrderAt_eq_top.mp ht)
    exact regular 2 (by norm_num) (by simpa using eq h2)
  have hder : analyticOrderAt (deriv R) s + 1 = analyticOrderAt R s := by
    simpa [hz] using (hu s hs).analyticOrderAt_deriv_add_one
  have eq : deriv R =ᶠ[𝓝 s] G * R := (eventually_mem_set.mpr (ho.mem_nhds hs)).mono fun _ h => heq h
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul (hg s hs) (hu s hs)] at hder
  have hle : analyticOrderAt R s + 1 ≤ analyticOrderAt R s :=
    (add_le_add_left (le_add_self : analyticOrderAt R s ≤ analyticOrderAt G s +
      analyticOrderAt R s) 1).trans_eq hder
  generalize analyticOrderAt R s = n at hle hm
  lift n to ℕ using hm
  exact (Nat.not_succ_le_self n) (by exact_mod_cast hle)
end
end Arche.Lessons.Astra.NtOscillation1.Regular
