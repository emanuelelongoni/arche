import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Morse's lemma in `ℝ^m`, by the route of `top.morse.lemma.proof`: the function is a quadratic form
that depends on the point, and a square root makes it constant. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped ContDiff Topology RealInnerProductSpace
namespace Arche.Lessons.ManifoldForms.Morse

/-- The inverse function theorem with a smooth inverse on an open set. -/
theorem ift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {a : E} (ha : a ∈ U) (A : E ≃L[ℝ] F) (hA : HasFDerivAt f (A : E →L[ℝ] F) a) :
    ∃ Θ : OpenPartialHomeomorph E F, a ∈ Θ.source ∧ Θ.source ⊆ U ∧ (Θ : E → F) = f ∧
      ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  have at' : ∀ x ∈ U, ContDiffAt ℝ ∞ f x := fun x hx => hf.contDiffAt (hU.mem_nhds hx)
  let Θ₀ := (at' a ha).toOpenPartialHomeomorph f hA (by simp)
  have cf : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  let V : Set E := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have oV : IsOpen V := cf.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have aV : a ∈ V := ⟨ha, A, hA.fderiv.symm⟩
  refine ⟨Θ₀.restrOpen V oV, ⟨(at' a ha).mem_toOpenPartialHomeomorph_source hA (by simp), aV⟩, fun x hx => hx.2.1,
    rfl, fun y hy => ?_⟩
  have h1 : Θ₀.symm y ∈ V := ((Θ₀.restrOpen V oV).map_target hy).2
  obtain ⟨B, hB⟩ := h1.2
  have h2 : HasFDerivAt Θ₀ (B : E →L[ℝ] F) (Θ₀.symm y) := by
    rw [hB]; exact ((at' _ h1.1).differentiableAt (by simp)).hasFDerivAt
  exact (Θ₀.contDiffAt_symm hy.1 h2 (at' _ h1.1)).contDiffWithinAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- The vector that represents a linear function. -/
def rep : (E →L[ℝ] ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun l => (InnerProductSpace.toDual ℝ E).symm l
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => (InnerProductSpace.toDual ℝ E).symm.map_smulₛₗ c a }

/-- A bilinear function as an operator: `⟪op B u, v⟫ = B u v`. -/
def op : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E rep

lemma op_inner (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : ⟪op B u, v⟫ = B u v :=
  InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E) (x := v) (y := B u)

/-- Step 2: a square root of a family of forms, `S R S = T` for `T` near `Q = R⁻¹`. -/
lemma square_root {Q R : (E →L[ℝ] E)} (h1 : Q * R = 1) (h2 : R * Q = 1) (hQ : ContinuousLinearMap.adjoint Q = Q) :
    ∃ W, IsOpen W ∧ Q ∈ W ∧ ∃ σ : (E →L[ℝ] E) → (E →L[ℝ] E), ContDiffOn ℝ ∞ σ W ∧ σ Q = Q ∧
      ∀ᶠ T in 𝓝 Q, T ∈ W ∧ σ T * R * σ T = T ∧
        (ContinuousLinearMap.adjoint T = T → ContinuousLinearMap.adjoint (σ T) = σ T) := by
  have hR : ContinuousLinearMap.adjoint R = R := by
    have a1 : ContinuousLinearMap.adjoint R * Q = 1 := by
      have := congrArg ContinuousLinearMap.adjoint h1
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hQ] at this
      exact this.trans ContinuousLinearMap.adjoint_id
    calc _ = ContinuousLinearMap.adjoint R * (Q * R) := by rw [h1, mul_one]
      _ = R := by rw [← mul_assoc, a1, one_mul]
  let F (S : (E →L[ℝ] E)) : (E →L[ℝ] E) := S * R * S
  have cF : ContDiff ℝ ∞ F := (contDiff_id.mul contDiff_const).mul contDiff_id
  let A : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) := ContinuousLinearEquiv.ofContinuousLinearMap ((2 : ℝ) • .id ℝ _) ((1 / 2 : ℝ) • .id ℝ _)
    (ContinuousLinearMap.ext fun x => by change (2 : ℝ) • (1 / 2 : ℝ) • x = x; rw [smul_smul]; norm_num)
    (ContinuousLinearMap.ext fun x => by change (1 / 2 : ℝ) • (2 : ℝ) • x = x; rw [smul_smul]; norm_num)
  have dF : HasFDerivAt F (A : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) Q := by
    have := ((hasFDerivAt_id (𝕜 := ℝ) Q).mul_const' R).mul' (hasFDerivAt_id (𝕜 := ℝ) Q)
    refine this.congr_fderiv (ContinuousLinearMap.ext fun X => ?_)
    change (Q * R) * X + (X * R) * Q = (2 : ℝ) • X
    rw [h1, one_mul, mul_assoc, h2, mul_one, two_smul]
  obtain ⟨Θ, t1, -, t3, t4⟩ := ift isOpen_univ cF.contDiffOn (mem_univ Q) A dF
  have FQ : Θ Q = Q := by rw [t3]; change Q * R * Q = Q; rw [h1, one_mul]
  have s1 : Θ.symm Q = Q := by have := Θ.left_inv t1; rwa [FQ] at this
  have QT : Q ∈ Θ.target := by have := Θ.map_source t1; rwa [FQ] at this
  refine ⟨Θ.target, Θ.open_target, QT, Θ.symm, t4, s1, ?_⟩
  have c1 : Tendsto Θ.symm (𝓝 Q) (𝓝 Q) := by
    have := Θ.continuousAt_symm QT; unfold ContinuousAt at this; rwa [s1] at this
  have c2 : Tendsto (fun T => ContinuousLinearMap.adjoint (Θ.symm T)) (𝓝 Q) (𝓝 Q) := by
    have := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.tendsto Q
    rw [hQ] at this; exact this.comp c1
  filter_upwards [Θ.open_target.mem_nhds QT, c2 (Θ.open_source.mem_nhds t1)] with T a1 a2
  have a3 : Θ.symm T * R * Θ.symm T = T := by have := Θ.right_inv a1; rwa [t3] at this
  refine ⟨a1, a3, fun a4 => ?_⟩
  refine Θ.injOn a2 (Θ.map_target a1) ?_
  rw [t3]
  change ContinuousLinearMap.adjoint (Θ.symm T) * R * ContinuousLinearMap.adjoint (Θ.symm T) = Θ.symm T * R * Θ.symm T
  have := congrArg ContinuousLinearMap.adjoint a3
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.adjoint_comp, hR, a4] at this
  rw [a3, mul_assoc]; exact this

section family
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : E → X} (hq : ContDiff ℝ ∞ q)
include hq
lemma fam : ContDiff ℝ ∞ (fun z : E × ℝ => (1 - z.2) • q (z.2 • z.1)) :=
  (contDiff_const.sub contDiff_snd).smul (hq.comp (contDiff_snd.smul contDiff_fst))
lemma fam_cont (x : E) : Continuous fun t : ℝ => (1 - t) • q (t • x) :=
  (fam hq).continuous.comp (by fun_prop : Continuous fun t : ℝ => (x, t))
lemma fam_int (x : E) : IntervalIntegrable (fun t : ℝ => (1 - t) • q (t • x)) MeasureTheory.volume 0 1 :=
  (fam_cont hq x).intervalIntegrable _ _
lemma fam_smooth [CompleteSpace X] : ContDiff ℝ ∞ fun x : E => ∫ t in (0 : ℝ)..1, (1 - t) • q (t • x) :=
  ContDiff.parametric_intervalIntegral (n := (⊤ : ℕ∞)) (fam hq)
lemma fam_zero [CompleteSpace X] : ∫ t in (0 : ℝ)..1, (1 - t) • q (t • (0 : E)) = (1 / 2 : ℝ) • q 0 := by
  simp only [smul_zero]
  rw [intervalIntegral.integral_smul_const]
  congr 1
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t) 1, integral_id]; norm_num
end family

lemma fam_apply {q : E → E →L[ℝ] E →L[ℝ] ℝ} (hq : ContDiff ℝ ∞ q) (x u v : E) :
    (∫ t in (0 : ℝ)..1, (1 - t) • q (t • x)) u v = ∫ t in (0 : ℝ)..1, (1 - t) * q (t • x) u v := by
  have h1 : ContDiff ℝ ∞ fun x => q x u := hq.clm_apply contDiff_const
  rw [ContinuousLinearMap.intervalIntegral_apply (fam_int hq x)]
  exact ContinuousLinearMap.intervalIntegral_apply (φ := fun t : ℝ => (1 - t) • q (t • x) u) (fam_int h1 x) v

lemma taylor {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : fderiv ℝ g 0 = 0) (x : E) :
    g x = g 0 + ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ g) (t • x) x x := by
  have g1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have g2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := g1.fderiv_right (by simp)
  have g3 : ContDiff ℝ ∞ fun y => fderiv ℝ (fderiv ℝ g) y x x := (g2.clm_apply contDiff_const).clm_apply contDiff_const
  have dl (t : ℝ) : HasDerivAt (fun t : ℝ => t • x) x t := by simpa using (hasDerivAt_id t).smul_const x
  have d1 (t : ℝ) : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g (t • x) x) t :=
    ((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (dl t)
  have d2 (t : ℝ) : HasDerivAt (fun t : ℝ => fderiv ℝ g (t • x) x) (fderiv ℝ (fderiv ℝ g) (t • x) x x) t := by
    have h1 : HasFDerivAt (fun y => fderiv ℝ g y x) ((fderiv ℝ (fderiv ℝ g) (t • x)).flip x) (t • x) := by
      have := ((g1.differentiable (by simp)) (t • x)).hasFDerivAt.clm_apply (hasFDerivAt_const x (t • x))
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    exact h1.comp_hasDerivAt t (dl t)
  have d3 (t : ℝ) : HasDerivAt (fun t : ℝ => (1 - t) * fderiv ℝ g (t • x) x + g (t • x))
      ((1 - t) * fderiv ℝ (fderiv ℝ g) (t • x) x x) t := by
    have := (((hasDerivAt_id t).const_sub 1).mul (d2 t)).add (d1 t)
    refine this.congr_deriv ?_
    change -1 * fderiv ℝ g (t • x) x + (1 - t) * _ + _ = (1 - t) * _
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d3 t) (fam_int g3 x)]
  simp [h0]

/-- Step 1: `g(x) = g(0) + B(x)(x, x)`. -/
lemma variable_form {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : fderiv ℝ g 0 = 0) :
    ∃ B : E → E →L[ℝ] E →L[ℝ] ℝ, ContDiff ℝ ∞ B ∧ (∀ x, g x = g 0 + B x x x) ∧
      B 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ g) 0 ∧ ∀ x u v, B x u v = B x v u := by
  have g1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have g2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := g1.fderiv_right (by simp)
  refine ⟨_, fam_smooth g2, fun x => ?_, fam_zero g2, fun x u v => ?_⟩
  · rw [fam_apply g2]; exact taylor hg h0 x
  · rw [fam_apply g2, fam_apply g2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := (hg.contDiffAt (x := t • x)).isSymmSndFDerivAt (by simp) u v
    exact congrArg (fun a => (1 - t) * a) this

/-- Steps 2 and 3: new coordinates in which the form is constant. -/
lemma constant_form {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : fderiv ℝ g 0 = 0)
    (hd : IsUnit (op (fderiv ℝ (fderiv ℝ g) 0))) :
    ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧ ∃ z : E → E, ContDiffOn ℝ ∞ z U ∧ z 0 = 0 ∧
      HasFDerivAt z (.id ℝ (E)) 0 ∧
      ∀ x ∈ U, g x = g 0 + (1 / 2) * ⟪op (fderiv ℝ (fderiv ℝ g) 0) (z x), z x⟫ := by
  obtain ⟨B, b1, b2, b3, b4⟩ := variable_form hg h0
  let T (x : E) : (E →L[ℝ] E) := op (B x)
  have cop : ContDiff ℝ ∞ (fun B : E →L[ℝ] E →L[ℝ] ℝ => op B) := ContinuousLinearMap.contDiff _
  have cT : ContDiff ℝ ∞ T := cop.comp b1
  set H := op (fderiv ℝ (fderiv ℝ g) 0)
  have T0 : T 0 = (1 / 2 : ℝ) • H := by change op (B 0) = _; rw [b3, map_smul]
  have adj (x : E) : ContinuousLinearMap.adjoint (T x) = T x := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    intro u v; rw [op_inner, real_inner_comm, op_inner, b4]
  obtain ⟨R, r1, r2⟩ : ∃ R, T 0 * R = 1 ∧ R * T 0 = 1 := by
    obtain ⟨h, hh⟩ := hd
    refine ⟨(2 : ℝ) • ↑h⁻¹, ?_, ?_⟩ <;> rw [T0, ← hh, smul_mul_smul_comm] <;> simp
  obtain ⟨W, w1, w2, σ, w3, w4, w5⟩ := square_root r1 r2 (adj 0)
  obtain ⟨U, u1, u2, u3⟩ := eventually_nhds_iff.1 (cT.continuous.continuousAt.eventually w5)
  let S (x : E) : (E →L[ℝ] E) := σ (T x)
  have cS : ContDiffOn ℝ ∞ S U := w3.comp cT.contDiffOn fun x hx => (u1 x hx).1
  refine ⟨U, u2, u3, fun x => R (S x x), R.contDiff.comp_contDiffOn (cS.clm_apply contDiffOn_id), by simp, ?_, fun x hx => ?_⟩
  · have s1 := ((cS.contDiffAt (u2.mem_nhds u3)).differentiableAt (by simp)).hasFDerivAt
    have s2 := R.hasFDerivAt.comp (0 : E) (s1.clm_apply (hasFDerivAt_id 0))
    refine s2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e1 : S 0 = T 0 := w4
    have e2 : R (T 0 v) = v := DFunLike.congr_fun r2 v
    simp [e1, e2]
  · obtain ⟨-, a1, a2⟩ := u1 x hx
    have a3 := a2 (adj x)
    have e1 : H = (2 : ℝ) • T 0 := by rw [T0, smul_smul]; norm_num
    have e2 : T 0 (R (S x x)) = S x x := DFunLike.congr_fun r1 _
    have e3 : T x x = S x (R (S x x)) := (DFunLike.congr_fun a1 x).symm
    have e4 : B x x x = ⟪S x x, R (S x x)⟫ := by
      rw [← op_inner]
      change ⟪T x x, x⟫ = _
      rw [e3, ← ContinuousLinearMap.adjoint_inner_right, a3, real_inner_comm]
    rw [b2 x, e4, e1]
    change _ = _ + (1 / 2) * ⟪(2 : ℝ) • T 0 (R (S x x)), R (S x x)⟫
    rw [e2, real_inner_smul_left]; ring

end Arche.Lessons.ManifoldForms.Morse
