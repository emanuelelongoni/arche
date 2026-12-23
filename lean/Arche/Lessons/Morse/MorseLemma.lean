import Arche.Lessons.Morse.SignedSquares

/-! Morse's lemma (top.morse.lemma). -/
noncomputable section
namespace Arche.Lessons.Morse.MorseLemma
open Shared SmoothSquareRoot SecondOrder SignedSquares Topology Set
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {f : X n → ℝ} {U : Set (X n)}

lemma square_inner (B C : X n →L[ℝ] X n) (x : X n) : ⟪square B C x,x⟫ = ⟪B (C x),C x⟫ :=
  ContinuousLinearMap.adjoint_inner_left C x (B (C x))

/-- Step 3, first part. Near `0` there is a smooth map `z(x) = C(x)x` with the derivative `1` at `0`
and `f(x) = f(0) + zᵀB₀z`, where `B₀` is half the matrix of the second derivatives. -/
lemma coordinates (ho : IsOpen U) (h0 : (0 : X n) ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (crit : grad f 0 = 0) (non : Nondegenerate f 0) :
    ∃ O, IsOpen O ∧ (0 : X n) ∈ O ∧ O ⊆ U ∧ ∃ z : X n → X n, z 0 = 0 ∧ ContDiffOn ℝ ∞ z O ∧
      HasFDerivAt z (ContinuousLinearMap.id ℝ (X n)) 0 ∧
      ∀ x ∈ O, f x = f 0 + (1/2) * ⟪second f 0 (z x),z x⟫ := by
  obtain ⟨r,hr,ball,smooth,start,form⟩ := secondOrder ho hf h0 crit
  have m0 : (0 : X n) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have inv : (average f 0).IsInvertible := by
    rw [Nondegenerate,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      ← gradDet (gradDiff ho hf h0)] at non
    have d : (average f 0).det ≠ 0 := by
      rw [start]
      change LinearMap.det ((1/2 : ℝ) • (second f 0 : X n →ₗ[ℝ] X n)) ≠ 0
      rw [LinearMap.det_smul]
      exact mul_ne_zero (by positivity) non
    exact ⟨(average f 0).toContinuousLinearEquivOfDetNeZero d,by ext; rfl⟩
  obtain ⟨N,oN,mN,G,sG,G0,root⟩ := squareRoot (form 0 m0).1 inv
  let O := Metric.ball (0 : X n) r ∩ average f ⁻¹' N
  have oO : IsOpen O := smooth.continuousOn.isOpen_inter_preimage Metric.isOpen_ball oN
  have mO : (0 : X n) ∈ O := ⟨m0,mN⟩
  have sC : ContDiffOn ℝ ∞ (fun x => G (average f x)) O :=
    sG.comp (smooth.mono inter_subset_left) fun _ hx => hx.2
  refine ⟨O,oO,mO,inter_subset_left.trans ball,fun x => G (average f x) x,map_zero _,
    sC.clm_apply contDiffOn_id,?_,fun x hx => ?_⟩
  · have d := ((sC.contDiffAt (oO.mem_nhds mO)).differentiableAt (by simp)).hasFDerivAt
    convert! d.clm_apply (hasFDerivAt_id (0 : X n)) using 1
    rw [G0]
    ext
    simp
  · have e := root _ hx.2 (form x hx.1).1
    have a := square_inner (average f 0) (G (average f x)) x
    rw [e] at a
    have b (v : X n) : ⟪average f 0 v,v⟫ = (1/2) * ⟪second f 0 v,v⟫ := by
      rw [start]
      exact real_inner_smul_left _ _ _
    rw [(form x hx.1).2,a,b]

/-- top.morse.lemma.proof. The map `y` is a bijection between open neighbourhoods `W` and `V` of `0`
with `y(0) = 0`, it is smooth in both directions, and `f` is a sum and difference of squares in the
coordinates `y`. The number of minus signs is the number of the negative eigenvalues of the matrix of
the second derivatives, counted with multiplicity. -/
theorem morseLemma (n : ℕ) {U : Set (X n)} (ho : IsOpen U) (h0 : (0 : X n) ∈ U) {f : X n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (crit : grad f 0 = 0) (non : Nondegenerate f 0) :
    ∃ h : (hess f 0).IsHermitian, ∃ W V : Set (X n), IsOpen W ∧ IsOpen V ∧ 0 ∈ W ∧ W ⊆ U ∧ 0 ∈ V ∧
      ∃ y g : X n → X n, y 0 = 0 ∧ BijOn y W V ∧ MapsTo g V W ∧ InvOn g y W V ∧
        ContDiffOn ℝ ∞ y W ∧ ContDiffOn ℝ ∞ g V ∧
        ∀ x ∈ W, f x = f 0 - ∑ j with j.val < negatives h, (y x j)^2 +
          ∑ j with ¬ j.val < negatives h, (y x j)^2 := by
  have h : (hess f 0).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hess_symm ((hf.contDiffAt (ho.mem_nhds h0)).of_le (by simp))
  obtain ⟨O,oO,mO,sub,z,z0,sz,dz,form⟩ := coordinates ho h0 hf crit non
  obtain ⟨A,hA⟩ := signedSquares h non (secondSym ho hf h0) (second_apply ho hf h0)
  let y := fun x => A (z x)
  have sy : ContDiffOn ℝ ∞ y O := A.contDiff.comp_contDiffOn sz
  have dy : HasFDerivAt y (A : X n →L[ℝ] X n) 0 := A.hasFDerivAt.comp 0 dz
  have y0 : y 0 = 0 := by change A (z 0) = 0; rw [z0,map_zero]
  obtain ⟨W,V,oW,oV,mW,WO,mV,bij,g,maps,inv,sg⟩ := smoothInverse oO sy mO A dy
  rw [y0] at mV
  refine ⟨h,W,V,oW,oV,mW,WO.trans sub,mV,y,g,y0,bij,maps,inv,sy.mono WO,sg,fun x hx => ?_⟩
  rw [form x (WO hx),hA]
  ring

end Arche.Lessons.Morse.MorseLemma
