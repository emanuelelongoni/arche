import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The residue theorem for a rectangle and simple poles. The atoms of this folder cite
`ana.complex.residue`, whose certificate is for circles, and say that its proof is valid for
rectangles: subtract the polar parts, and the integral of `1/(z-p)` along the boundary is `2πi`. -/

open Set Filter Complex
open scoped Topology Real Interval
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Shared

/-- The integral along the boundary of the rectangle `[a,b] × [c,d]`, counterclockwise. -/
def rect (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b, f (x + c * I)) - (∫ x in a..b, f (x + d * I)) +
    I * (∫ y in c..d, f (b + y * I)) - I * (∫ y in c..d, f (a + y * I))

variable {a b c d : ℝ} {f g : ℂ → ℂ} {p : ℂ}

/-- Points of the closed rectangle. -/
def R (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d}
/-- Points of the open rectangle. -/
def Ro (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d}

lemma horiz (h : a < b) (t : ℝ) (hf : ∀ x ∈ Icc a b, ContinuousAt f (x + t * I)) :
    IntervalIntegrable (fun x : ℝ => f (x + t * I)) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le h.le] at hx
    exact (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + t * I) (hf x hx)
      (by fun_prop)).continuousWithinAt

lemma vert (h : c < d) (t : ℝ) (hf : ∀ y ∈ Icc c d, ContinuousAt f (t + y * I)) :
    IntervalIntegrable (fun y : ℝ => f (t + y * I)) MeasureTheory.volume c d :=
  ContinuousOn.intervalIntegrable fun x hx => by
    rw [uIcc_of_le h.le] at hx
    exact (ContinuousAt.comp (f := fun y : ℝ => (t : ℂ) + y * I) (hf x hx)
      (by fun_prop)).continuousWithinAt

lemma rectAdd (h : a < b) (k : c < d)
    (hf : ∀ z ∈ R a b c d, z ∉ Ro a b c d → ContinuousAt f z)
    (hg : ∀ z ∈ R a b c d, z ∉ Ro a b c d → ContinuousAt g z) :
    rect (fun z => f z + g z) a b c d = rect f a b c d + rect g a b c d := by
  have H {u : ℂ → ℂ} (hu : ∀ z ∈ R a b c d, z ∉ Ro a b c d → ContinuousAt u z) :
      IntervalIntegrable (fun x : ℝ => u (x + c * I)) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x : ℝ => u (x + d * I)) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun y : ℝ => u (b + y * I)) MeasureTheory.volume c d ∧
      IntervalIntegrable (fun y : ℝ => u (a + y * I)) MeasureTheory.volume c d := by
    refine ⟨horiz h _ fun x hx => hu _ ?_ ?_, horiz h _ fun x hx => hu _ ?_ ?_,
      vert k _ fun x hx => hu _ ?_ ?_, vert k _ fun x hx => hu _ ?_ ?_⟩ <;>
      simp_all [R, Ro, h.le, k.le]
  obtain ⟨a1, a2, a3, a4⟩ := H hf
  obtain ⟨b1, b2, b3, b4⟩ := H hg
  unfold rect
  rw [intervalIntegral.integral_add a1 b1, intervalIntegral.integral_add a2 b2,
    intervalIntegral.integral_add a3 b3, intervalIntegral.integral_add a4 b4]
  ring

/-- Cauchy's theorem for the rectangle. -/
lemma rectZero (h : a < b) (k : c < d) (hf : ∀ z ∈ R a b c d, DifferentiableAt ℂ f z) :
    rect f a b c d = 0 := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a, c⟩ : ℂ) ⟨b, d⟩ (fun z hz => (hf z (by
      rw [mem_reProdIm] at hz
      simpa [R, uIcc_of_le h.le, uIcc_of_le k.le] using hz)).differentiableWithinAt)
  simpa [rect, smul_eq_mul] using H

/-- The integral of `1/z` along a segment on which a branch of the logarithm exists. -/
lemma sideLog (w : ℂ) (s : ℂ) (a b : ℝ)
    (h : ∀ x ∈ uIcc a b, w + x * s ∈ slitPlane) :
    s * ∫ x in a..b, 1 / (w + x * s) = log (w + b * s) - log (w + a * s) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => log (w + x * s)) (fun x hx => ?_) ?_
  · have d : HasDerivAt (fun x : ℝ => w + x * s) s x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.mul_const s).const_add w
    simpa [div_eq_mul_inv, mul_comm] using d.clog_real (h x hx)
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have := slitPlane_ne_zero (h x hx)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

private lemma logNeg {z : ℂ} (h : 0 < z.im) : log z - log (-z) = π * I := by
  rw [log, log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast; ring

/-- The angle around an interior point grows by `2π`, computed with branches of the logarithm. -/
lemma rectPole (hp : p ∈ Ro a b c d) : rect (fun z => 1 / (z - p)) a b c d = 2 * π * I := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have bot := sideLog (c * I - p) 1 a b (fun x _ => .inr (by simp; linarith))
  have top := sideLog (d * I - p) 1 a b (fun x _ => .inr (by simp; linarith))
  have rig := sideLog (b - p) I c d (fun x _ => .inl (by simp; linarith))
  have lef := sideLog (-(a - p)) (-I) c d (fun x _ => .inl (by simp; linarith))
  have e (y : ℝ) : 1 / (-(a - p) + y * -I) = -(1 / ((a : ℂ) + y * I - p)) := by
    rw [← one_div_neg_eq_neg_one_div]; ring_nf
  simp_rw [e] at lef
  rw [intervalIntegral.integral_neg] at lef
  have D := logNeg (z := a + d * I - p) (by simp; linarith)
  have A := logNeg (z := -(a + c * I - p)) (by simp; linarith)
  unfold rect
  simp only [one_mul, mul_one] at bot top
  simp_rw [show ∀ x : ℝ, (x : ℂ) + c * I - p = c * I - p + x by intro x; ring,
    show ∀ x : ℝ, (x : ℂ) + d * I - p = d * I - p + x by intro x; ring,
    show ∀ y : ℝ, (b : ℂ) + y * I - p = b - p + y * I by intro x; ring]
  rw [bot, top, rig]
  rw [neg_mul_neg] at lef
  rw [lef]
  rw [neg_neg] at A
  rw [show (d * I - p + a : ℂ) = a + d * I - p by ring,
    show (c * I - p + a : ℂ) = a + c * I - p by ring,
    show (b - p + d * I : ℂ) = d * I - p + b by ring,
    show (b - p + c * I : ℂ) = c * I - p + b by ring,
    show (-(a - p) + d * -I : ℂ) = -(a + d * I - p) by ring,
    show (-(a - p) + c * -I : ℂ) = -(a + c * I - p) by ring]
  linear_combination D + A

/-- The residue theorem for a rectangle; at each `p ∈ S` there is at most a simple pole, with the
residue `r p`. -/
theorem residue (h : a < b) (k : c < d) (S : Finset ℂ) (r : ℂ → ℂ)
    (hS : ∀ p ∈ S, p ∈ Ro a b c d)
    (hf : ∀ z ∈ R a b c d, z ∉ S → DifferentiableAt ℂ f z)
    (hr : ∀ p ∈ S, Tendsto (fun z => (z - p) * f z) (𝓝[≠] p) (𝓝 (r p))) :
    rect f a b c d = 2 * π * I * ∑ p ∈ S, r p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [rectZero h k (fun z hz => hf z hz (by simp))]
  | insert p S hpS ih =>
    have hp := hS p (by simp)
    have opR : Ro a b c d ∈ 𝓝 p := by
      have : IsOpen (Ro a b c d) :=
        (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
      exact this.mem_nhds hp
    have sub : Ro a b c d ⊆ R a b c d := fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have pol {z : ℂ} (hz : z ≠ p) : DifferentiableAt ℂ (fun z => r p * (1 / (z - p))) z := by
      have := sub_ne_zero.mpr hz
      fun_prop (disch := assumption)
    let g := fun z => f z - r p * (1 / (z - p))
    let F := Function.update g p (limUnder (𝓝[≠] p) g)
    have off {z : ℂ} (hz : z ≠ p) : F =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact Function.update_of_ne hw _ _
    let U := Ro a b c d ∩ (S : Set ℂ)ᶜ
    have hU : U ∈ 𝓝 p := inter_mem opR (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hpS)
    have hg {z : ℂ} (hz : z ∈ R a b c d) (hs : z ∉ S) (hn : z ≠ p) : DifferentiableAt ℂ g z :=
      (hf z hz (by simp [hn, hs])).sub (pol hn)
    have lim : (fun z => g z - g p) =o[𝓝[≠] p] fun z => (z - p)⁻¹ := by
      have cst : (fun _ : ℂ => g p) =o[𝓝[≠] p] fun z => (z - p)⁻¹ := by
        rw [Asymptotics.isLittleO_iff_tendsto' (by
          filter_upwards [self_mem_nhdsWithin] with z hz h0
          exact absurd h0 (inv_ne_zero (sub_ne_zero.mpr hz)))]
        have : Tendsto (fun z => g p * (z - p)) (𝓝 p) (𝓝 (g p * (p - p))) :=
          Continuous.tendsto (by fun_prop) p
        simpa using this.mono_left nhdsWithin_le_nhds
      refine .sub ?_ cst
      rw [Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with z hz h0
        exact absurd h0 (inv_ne_zero (sub_ne_zero.mpr hz)))]
      have t := (hr p (by simp)).sub_const (r p)
      rw [sub_self] at t
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr (show z ≠ p from hz)
      simp only [g]
      field_simp
    have atp : DifferentiableAt ℂ F p :=
      (Complex.differentiableOn_update_limUnder_of_isLittleO hU
        (fun z hz => (hg (sub hz.1.1) hz.1.2 hz.2).differentiableWithinAt) lim).differentiableAt hU
    have hF : ∀ z ∈ R a b c d, z ∉ S → DifferentiableAt ℂ F z := by
      intro z hz hs
      by_cases hn : z = p
      · exact hn ▸ atp
      · exact (hg hz hs hn).congr_of_eventuallyEq (off hn)
    have rest := ih (f := F) (fun q hq => hS q (by simp [hq])) hF (by
      intro q hq
      have qp : q ≠ p := by rintro rfl; exact hpS hq
      have z0 : Tendsto (fun z => (z - q) * (r p * (1 / (z - p)))) (𝓝 q)
          (𝓝 ((q - q) * (r p * (1 / (q - p))))) :=
        ((continuousAt_id.sub_const q).mul (pol qp).continuousAt)
      have t := (hr q (by simp [hq])).sub (z0.mono_left nhdsWithin_le_nhds)
      rw [sub_self, zero_mul, sub_zero] at t
      refine t.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (off qp)] with z hz
      rw [hz]; ring)
    have bd {z : ℂ} (hz : z ∉ Ro a b c d) : z ≠ p := by rintro rfl; exact hz hp
    have nS {z : ℂ} (hz : z ∉ Ro a b c d) : z ∉ S := fun h => hz (hS z (by simp [h]))
    have edges {u v : ℂ → ℂ} (huv : ∀ z ∉ Ro a b c d, u z = v z) :
        rect u a b c d = rect v a b c d := by
      unfold rect
      congr 2 <;> [congr 1; skip; skip]
      all_goals first
        | (congr 1; refine intervalIntegral.integral_congr fun x _ => huv _ ?_; simp [Ro])
        | (refine intervalIntegral.integral_congr fun x _ => huv _ ?_; simp [Ro])
    have e : rect f a b c d = rect (fun z => F z + r p * (1 / (z - p))) a b c d := by
      refine edges fun z hz => ?_
      rw [show F z = g z from Function.update_of_ne (bd hz) _ _]
      simp [g]
    rw [e, rectAdd h k (fun z hz hz' => (hF z hz (nS hz')).continuousAt)
      (fun z _ hz' => (pol (bd hz')).continuousAt), rest, Finset.sum_insert hpS]
    have m : rect (fun z => r p * (1 / (z - p))) a b c d = r p * (2 * π * I) := by
      rw [← rectPole hp]
      unfold rect
      simp only [intervalIntegral.integral_const_mul]
      ring
    rw [m]; ring

end Arche.Lessons.ExplicitFormula.Shared
