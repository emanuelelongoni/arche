import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Arche.Lessons.Morse.Shared
import Arche.Lessons.Morse.SmoothSquareRoot

/-! A function near a critical point as a quadratic form with a variable matrix (step 1 of
top.morse.lemma.proof), and a constant change of coordinates (end of step 3). -/
noncomputable section
namespace Arche.Lessons.Morse.SecondOrder
open Shared SmoothSquareRoot Topology Set
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {f : X n → ℝ} {U : Set (X n)} {x : X n}

lemma gradInner (u : X n) : fderiv ℝ f x u = ⟪grad f x,u⟫ := by
  have h : u = ∑ i, u i • unit i := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

lemma gradInfinity (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (grad f) U :=
  gradSmooth ho hf (by simp)

lemma gradDiff (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ (grad f) x :=
  ((gradInfinity ho hf).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

/-- The matrix of the second derivatives as an operator. -/
def second (f : X n → ℝ) (x : X n) : X n →L[ℝ] X n := fderiv ℝ (grad f) x

lemma secondSmooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (second f) U :=
  (gradInfinity ho hf).fderiv_of_isOpen ho (by simp)

lemma second_apply (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (i j : Fin n) :
    ⟪second f x (unit i),unit j⟫ = hess f x i j := by
  rw [EuclideanSpace.inner_single_right]
  simp only [one_mul]
  exact gradEntry (gradDiff ho hf hx) i j

lemma secondSym (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    second f x ∈ SymMat (X n) := by
  have hs := hess_symm ((hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  rw [mem_sym]
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
  intro i
  ext j
  have a := second_apply ho hf hx i j
  have b := second_apply ho hf hx j i
  have c : hess f x i j = hess f x j i := congrFun (congrFun hs j) i
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  have coord (v : X n) : v j = ⟪v,unit j⟫ := by simp [EuclideanSpace.inner_single_right]
  change (ContinuousLinearMap.adjoint (second f x) (unit i)) j = (second f x (unit i)) j
  rw [coord,coord (second f x (unit i))]
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm,a,b,c]

/-- The matrix `B(x) = ∫₀¹ (1-t) D²f(tx) dt`. -/
def average (f : X n → ℝ) (x : X n) : X n →L[ℝ] X n :=
  ∫ t in (0:ℝ)..1, (1 - t) • second f (t • x)

/-- Step 1. On a ball around `0` in `U` the function is `f(0) + xᵀB(x)x` with symmetric matrices `B(x)`
that depend smoothly on `x`, and `B(0)` is half the matrix of the second derivatives. -/
theorem secondOrder (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (h0 : (0 : X n) ∈ U)
    (crit : grad f 0 = 0) : ∃ r > 0, Metric.ball 0 r ⊆ U ∧
      ContDiffOn ℝ ∞ (average f) (Metric.ball 0 r) ∧ average f 0 = (1/2 : ℝ) • second f 0 ∧
      ∀ x ∈ Metric.ball 0 r, average f x ∈ SymMat (X n) ∧ f x = f 0 + ⟪average f x x,x⟫ := by
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp ho 0 h0
  have line {x : X n} (hx : x ∈ Metric.ball 0 r) {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) : t • x ∈ U := by
    rw [uIcc_of_le zero_le_one] at ht
    apply ball
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx
  have joint : ContDiffOn ℝ ∞ (Function.uncurry fun (x : X n) (t : ℝ) => (1 - t) • second f (t • x))
      (Metric.ball 0 r ×ˢ uIcc 0 1) := by
    refine ContDiffOn.smul (contDiff_const.sub contDiff_snd).contDiffOn ?_
    exact (secondSmooth ho hf).comp (contDiff_snd.smul contDiff_fst).contDiffOn fun p hp => line hp.1 hp.2
  have cont {x : X n} (hx : x ∈ Metric.ball 0 r) :
      ContinuousOn (fun t : ℝ => (1 - t) • second f (t • x)) (uIcc 0 1) :=
    joint.continuousOn.comp (f := fun t : ℝ => (x,t)) (by fun_prop) fun t ht => ⟨hx,ht⟩
  refine ⟨r,hr,ball,ContDiffOn.parametric_intervalIntegral Metric.isOpen_ball joint,?_,
    fun x hx => ⟨?_,?_⟩⟩
  · unfold average
    simp only [smul_zero]
    rw [intervalIntegral.integral_smul_const]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const,integral_id]
    norm_num
  · rw [mem_sym]
    unfold average
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cont hx).intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [map_smul,mem_sym.mp (secondSym ho hf (line hx ht))]
  · -- `f(tx) + (1-t) φ'(t)` has the derivative `(1-t) φ''(t)`
    let ψ : ℝ → ℝ := fun t => f (t • x) + (1 - t) * ⟪grad f (t • x),x⟫
    have dψ (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt ψ (⟪((1 - t) • second f (t • x)) x,x⟫) t := by
      have hU := ho.mem_nhds (line hx ht)
      have dl : HasDerivAt (fun t : ℝ => t • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have d1 := ((hf.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dl
      have d2 := (gradDiff ho hf (line hx ht)).hasFDerivAt.comp_hasDerivAt t dl
      have d3 := d2.inner ℝ (hasDerivAt_const t x)
      have d4 := d1.add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul d3)
      convert! d4 using 1
      rw [gradInner]
      simp [second,real_inner_smul_left]
    have c : ContinuousOn (fun t : ℝ => ⟪((1 - t) • second f (t • x)) x,x⟫) (uIcc 0 1) :=
      ((cont hx).clm_apply continuousOn_const).inner continuousOn_const
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt dψ c.intervalIntegrable
    have swap : ∫ t in (0:ℝ)..1, ⟪((1 - t) • second f (t • x)) x,x⟫ = ⟪average f x x,x⟫ := by
      let L : (X n →L[ℝ] X n) →L[ℝ] ℝ :=
        (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ (X n) x)
      have hL (C : X n →L[ℝ] X n) : L C = ⟪C x,x⟫ := by
        change ⟪x,C x⟫ = _
        exact real_inner_comm _ _
      simp only [← hL]
      exact L.intervalIntegral_comp_comm (cont hx).intervalIntegrable
    rw [swap] at ftc
    rw [ftc]
    simp [ψ,crit]

end Arche.Lessons.Morse.SecondOrder
