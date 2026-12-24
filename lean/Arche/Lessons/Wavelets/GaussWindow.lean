import Arche.Lessons.ComplexAnalysis.Zeros
import Arche.Lessons.Wavelets.ZakZero

/-! The Gauss function as a window: `x.ana.wavelets.gauss-window.solution`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.GaussWindow

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.BalianLowBox
open Arche.Lessons.Wavelets.Uncertainty Arche.Lessons.Wavelets.Frames
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.Zak
open Arche.Lessons.Wavelets.ZakFrames Arche.Lessons.Wavelets.ZakZero

lemma gauss_norm (x : ℝ) : ‖gauss x‖ = Real.exp (-π * x^2) := by
  rw [gauss, show (-(π:ℂ) * (x:ℂ)^2) = ((-π * x^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp,
    Complex.ofReal_re]

lemma gauss_decay : Decay gauss 2 := by
  refine ⟨gauss_cont, fun x => ?_⟩
  rw [gauss_norm, neg_mul, Real.exp_neg, zpow_neg, ← div_eq_mul_inv,
    inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  have h1 := Real.add_one_le_exp (π * x^2)
  have h2 : x^2 ≤ π * x^2 := by nlinarith [sq_nonneg x, Real.pi_gt_three]
  have h3 : (1 + |x|)^(2:ℤ) ≤ 2 * (1 + x^2) := by
    norm_cast; nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  linarith

/-- Step 1: the terms for `k` and `-1-k` cancel. -/
lemma cancel (k : ℤ) : term gauss (-1 - k) (1/2, 1/2) = -term gauss k (1/2, 1/2) := by
  have g : gauss (1/2 + ((-1 - k : ℤ) : ℝ)) = gauss (1/2 + k) := by
    rw [gauss, gauss]; congr 1; push_cast; ring
  have e : w (1 + k) (1/2) = -w (-k) (1/2) := by
    have h1 : w 1 (1/2) = -1 := by
      rw [w, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
    have h2 : w (k + k) (1/2) = 1 := by
      rw [w, Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
    rw [show 1 + k = 1 + ((k + k) + -k) by ring, w_add, w_add, h1, h2]; ring
  simp only [term]
  rw [g, show -(-1 - k) = 1 + k by ring, e]; ring

lemma half_zero : zak gauss (1/2, 1/2) = 0 := by
  have h : ∑' k : ℤ, term gauss (-1 - k) (1/2, 1/2) = zak gauss (1/2, 1/2) :=
    (Equiv.subLeft (-1 : ℤ)).tsum_eq fun k => term gauss k (1/2, 1/2)
  simp only [cancel, tsum_neg] at h
  exact self_eq_neg.mp h.symm

/-! ### Step 2 -/

/-- The terms of `ϑ(z) = Σ e^{-πk²-2πkz}`. -/
def th (k : ℤ) (z : ℂ) : ℂ := Complex.exp (-π * (k:ℂ)^2 - 2 * π * k * z)

def theta (z : ℂ) : ℂ := ∑' k : ℤ, th k z

lemma th_bound {R : ℝ} (k : ℤ) {z : ℂ} (hz : ‖z‖ < R) :
    ‖th k z‖ ≤ Real.exp (π * (R+1)^2) * Real.exp (-(2 * π) * |(k:ℝ)|) := by
  rw [th, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : (-π * (k:ℂ)^2 - 2 * π * k * z).re = -π * (k:ℝ)^2 - 2 * π * (k * z.re) := by
    rw [show (-π * (k:ℂ)^2 - 2 * π * k * z) = ((-π * (k:ℝ)^2 : ℝ) : ℂ) - ((2 * π * k : ℝ) : ℂ) * z by
      push_cast; ring, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  rw [e]
  have h1 : -((k:ℝ) * z.re) ≤ |(k:ℝ)| * R := by
    calc _ ≤ |(k:ℝ) * z.re| := neg_le_abs _
      _ = |(k:ℝ)| * |z.re| := abs_mul _ _
      _ ≤ _ := by gcongr; exact (Complex.abs_re_le_norm z).trans hz.le
  have h2 : -(k:ℝ)^2 + 2 * (|(k:ℝ)| * R) ≤ (R+1)^2 - 2 * |(k:ℝ)| := by
    nlinarith [sq_nonneg (|(k:ℝ)| - (R+1)), sq_abs (k:ℝ)]
  have := mul_le_mul_of_nonneg_left (show -(k:ℝ)^2 - 2 * (k * z.re) ≤ (R+1)^2 - 2 * |(k:ℝ)| by linarith)
    Real.pi_pos.le
  linarith

lemma exp_sum : Summable fun k : ℤ => Real.exp (-(2 * π) * |(k:ℝ)|) := by
  have s : Summable fun n : ℕ => Real.exp (-(2 * π) * n) := by
    have := Real.summable_exp_nat_mul_iff.mpr (show -(2 * π) < 0 by linarith [Real.pi_pos])
    simpa only [mul_comm] using this
  exact Summable.of_nat_of_neg (by simpa using s) (by simpa using s)

/-- The series converges uniformly on bounded sets, so `ϑ` is an entire function. -/
lemma theta_entire : Differentiable ℂ theta := by
  intro z
  have h := Complex.differentiableOn_tsum_of_summable_norm (F := th) (U := Metric.ball 0 (‖z‖+1))
    (exp_sum.mul_left (Real.exp (π * (‖z‖+1+1)^2)))
    (fun k => by unfold th; fun_prop) Metric.isOpen_ball
    (fun k y hy => th_bound k (by simpa using hy))
  exact (h z (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- `Zg(x,ξ) = e^{-πx²} ϑ(x+iξ)`. -/
lemma zak_theta (p : ℝ × ℝ) : zak gauss p = gauss p.1 * theta (p.1 + p.2 * I) := by
  rw [zak, theta, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [term, gauss, w, th]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring_nf

/-- For real `z` all terms are positive. -/
lemma theta_ne : theta 0 ≠ 0 := by
  have e (k : ℤ) : th k 0 = ((Real.exp (-π * (k:ℝ)^2) : ℝ) : ℂ) := by rw [th]; push_cast; simp
  have s : Summable fun k : ℤ => Real.exp (-π * (k:ℝ)^2) := by
    have h : Summable fun k : ℤ => ‖th k 0‖ :=
      (exp_sum.mul_left (Real.exp (π * (1+1)^2))).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun k => th_bound k (by simp)
    refine h.congr fun k => ?_
    rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have q : theta 0 = ((∑' k : ℤ, Real.exp (-π * (k:ℝ)^2) : ℝ) : ℂ) := by
    rw [theta, Complex.ofReal_tsum]; exact tsum_congr e
  rw [q]
  exact Complex.ofReal_ne_zero.mpr
    (s.tsum_pos (fun k => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

/-- The zeros have no limit point, so there are at most countably many. -/
lemma zeros_countable : {z | theta z = 0}.Countable := by
  have iso (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, theta z ≠ 0 := by
    by_contra h
    obtain ⟨z, lim, hz⟩ := exists_seq_forall_of_frequently
      ((not_eventually.mp h).and_eventually self_mem_nhdsWithin)
    have t := ComplexAnalysis.Zeros.identity (U := univ) (f := theta) (g := fun _ => 0) isOpen_univ isConnected_univ (mem_univ a)
      theta_entire.differentiableOn (differentiableOn_const 0) z (fun _ => mem_univ _)
      (fun n => (hz n).2) (tendsto_nhds_of_tendsto_nhdsWithin lim) (fun n => not_not.mp (hz n).1)
    exact theta_ne (t (mem_univ 0))
  have d : DiscreteTopology {z | theta z = 0} := by
    rw [discreteTopology_subtype_iff]
    intro x _
    rw [← disjoint_iff, disjoint_principal_right]
    exact iso x
  exact countable_coe_iff.mp countable_of_Lindelof_of_discrete

lemma zak_ne : ∀ᵐ p : ℝ × ℝ, zak gauss p ≠ 0 := by
  have c : {p : ℝ × ℝ | theta (p.1 + p.2 * I) = 0}.Countable := by
    refine zeros_countable.preimage (f := fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ)) ?_
    intro p q h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact Prod.ext h1 h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (c.measure_zero volume)] with p hp z
  rw [zak_theta, mul_eq_zero] at z
  exact hp (z.resolve_left (Complex.exp_ne_zero _))

/-- x.ana.wavelets.gauss-window.solution. The span is dense; the family is not a frame for any
bounds; the sum of the series, which is continuous and represents `Zg`, is zero at `(1/2,1/2)`. -/
theorem gaussWindow :
    ⊤ ≤ (Submodule.span ℂ (Set.range (vec gauss2))).topologicalClosure ∧
    (∀ A B : ℝ, ¬ IsFrame ℂ (vec gauss2) A B) ∧
    Continuous (zak gauss) ∧ zak gauss =ᵐ[Q] Z (gauss2.toLp gauss) ∧
    zak gauss (1/2, 1/2) = 0 := by
  have ae : zak gauss =ᵐ[Q] Z (gauss2.toLp gauss) :=
    EventuallyEq.trans (ae_restrict_of_ae (zak_ae gauss_decay gauss2)) (ext_Q gauss2)
  refine ⟨(dense_iff gauss2).mpr ?_, fun A B => no_frame gauss_decay gauss2 (p := (1/2, 1/2))
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ half_zero A B, zak_cont gauss_decay, ae,
    half_zero⟩
  have n : ∀ᵐ p ∂Q, zak gauss p ≠ 0 := ae_restrict_of_ae zak_ne
  filter_upwards [ae, n] with p h1 h2
  rwa [← h1]

end
end Arche.Lessons.Wavelets.GaussWindow
