import Mathlib
import Arche.Lessons.Pde.MeanValue
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.LiouvilleDerivatives
open Arche.Lessons.Pde.MeanValue
variable {n : ℕ} {u : E n → ℝ}
def q (t : ℝ) := expNegInvGlue (1-t^2)
def ρ (y : E n) := q ‖y‖
lemma smooth : ContDiff ℝ 2 (ρ (n := n)) :=
  (expNegInvGlue.contDiff (n := 2)).comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))

lemma supportρ : Function.support (ρ (n := n)) ⊆ B n := by
  intro y h
  simp [Function.mem_support,ρ,q] at h
  simp [B]
  nlinarith [norm_nonneg y]


lemma rescale (hu : harmonic u) (x : E n) (R : ℝ) :
    harmonic (fun y => u (x + R • y)) := by
  let T := fun y : E n => x + R • y
  have chain (f : E n → ℝ) (df : Differentiable ℝ f) (i : Fin n) :
      D (f ∘ T) i = fun y => R * D f i (T y) := by
    funext y
    have d := (df (T y)).hasFDerivAt.comp y
      (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul R).const_add x)
    unfold D
    erw [d.fderiv]
    simp [T]
  refine ⟨hu.1.comp (show ContDiff ℝ 2 T by unfold T; fun_prop),fun y => ?_⟩
  have dd (i) : D (D (u ∘ T) i) i y = R * (R * D (D u i) i (T y)) := by
    rw [chain _ (hu.1.differentiable (by decide))]
    have h := (smoothD hu.1 i).differentiable one_ne_zero
    change D (fun z => R * (D u i ∘ T) z) i y = _
    rw [← congrFun (chain _ h i) y]
    unfold D
    erw [((((h.comp (show Differentiable ℝ T by unfold T; fun_prop)) y).hasFDerivAt).const_mul R).fderiv]
    rfl
  change ∑ i, D (D (u ∘ T) i) i y = 0
  simp_rw [dd,← Finset.mul_sum,hu.2,mul_zero]

variable [Nonempty (Fin n)]
def mass (n : ℕ) := ∫ y in B n, ρ y
omit [Nonempty (Fin n)] in
lemma off (y : E n) (hy : 1 < ‖y‖) : ρ y = 0 ∧ fderiv ℝ ρ y = 0 := by
  have eq : ρ =ᶠ[𝓝 y] fun _ : E n => (0:ℝ) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact Function.notMem_support.mp (mt (fun h : z ∈ Function.support ρ => supportρ h) (by simp [B,(show 1 < ‖z‖ from hz).not_gt]))
  exact ⟨eq.eq_of_nhds,by rw [eq.fderiv_eq]; simp⟩

lemma reduceB (f : E n → ℝ) (cf : Continuous f) (z : ∀ y, 1 < ‖y‖ → f y = 0) :
    Integrable f ∧ (∫ y, f y) = ∫ y in B n, f y := by
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro y h
    simp only [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun a => h (z y a)
  refine ⟨cf.integrable_of_hasCompactSupport hs,?_⟩
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  have bd : ∀ᵐ y : E n, ‖y‖ ≠ 1 := by
    rw [ae_iff]
    simpa [sphere] using Measure.addHaar_sphere (volume : Measure (E n)) 0 1
  filter_upwards [bd] with y hy
  rcases lt_or_gt_of_ne hy with h|h
  · simp [indicator,h]
  simp [indicator,h.not_gt,z y h]


/-- Integrate sphere means against the normalized radial bump, keeping the
normalizing mass on the right. Coordinates are scaled to the unit ball. -/
lemma avg (hu : harmonic u) (x : E n) :
    convolution u ρ (ContinuousLinearMap.mul ℝ ℝ) volume x = u x * mass n := by
  have eq : bump (n := n) 1 = ρ := by ext y; simp [ρ,q,bump]
  have h := smoothMean hu.1.continuous (x := x) one_pos (fun _ ht _ => ballMean hu x ht)
  rw [eq] at h
  unfold mass
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
    Function.notMem_support.mp (fun h => hy (supportρ h)))]
  exact h

/-- Differentiate the convolution on the weight, then evaluate at the centre.
The reflection in the convolution accounts for the sign of the derivative. -/
lemma transfer (hu : harmonic u) (x : E n) (R : ℝ) (i : Fin n) :
    (∫ y in B n, u (x+R • y) * D ρ i (-y)) = R * (mass n * D u i x) := by
  let f := fun y : E n => u (x+R • y)
  have hf : harmonic f := rescale hu x R
  have cf := hf.1.continuous
  have dr := (smooth (n := n)).continuous_fderiv (by decide)
  have hs : HasCompactSupport (ρ (n := n)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (supportρ.trans ball_subset_closedBall)
  have d := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (cf.locallyIntegrable (μ := volume)) (smooth.of_le (by decide)) 0
  rw [funext (avg hf)] at d
  have chain : fderiv ℝ f 0 (e i) = R * D u i x := by
    have d' := ((hu.1.differentiable (by decide)) (x+R • (0:E n))).hasFDerivAt.comp (0:E n)
      (((hasFDerivAt_id (𝕜 := ℝ) (0:E n)).const_smul R).const_add x)
    erw [d'.fderiv]
    simp [D]
  have eq := congrArg (fun L : E n →L[ℝ] ℝ => L (e i))
    (d.unique (((hf.1.differentiable (by decide)) 0).hasFDerivAt.mul_const (mass n)))
  have red := reduceB (fun y => f y * D ρ i (-y)) (by unfold D; fun_prop)
    (fun y h => by simp [D,(off (-y) (by simpa using h)).2])
  change (∫ y in B n, f y * D ρ i (-y)) = _
  rw [← red.2]
  have conv := convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    (cf.locallyIntegrable (μ := volume)) (hs.fderiv ℝ) dr 0 (e i)
  rw [conv] at eq
  simp only [convolution_def,zero_sub,ContinuousLinearMap.mul_apply',
    smul_apply,smul_eq_mul,chain] at eq
  rw [mul_left_comm R]
  exact eq
lemma massPos : 0 < mass n := by
  have a := reduceB (ρ (n := n)) smooth.continuous (fun y h => (off y h).1)
  unfold mass
  rw [← a.2]
  exact integral_pos_of_integrable_nonneg_ne_zero smooth.continuous a.1
    (fun _ => expNegInvGlue.nonneg _) (x := 0)
    (expNegInvGlue.pos_of_pos (by simp : 0 < 1 - ‖(0 : E n)‖^2)).ne'

/-- ana.pde.liouville.proof-by-derivatives, step 1. One bound for the whole dimension. -/
theorem estimate (n : ℕ) [Nonempty (Fin n)] :
    ∃ C : ℝ, ∀ u : E n → ℝ, harmonic u → (∀ z, 0 ≤ u z) →
    ∀ x i (R : ℝ), 0 < R → |D u i x| ≤ C / R * u x := by
  have dr := (smooth (n := n)).continuous_fderiv (by decide)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
    dr.continuousOn
  refine ⟨volume.real (B n) * K / mass n,fun u hu hp x i R hR => ?_⟩
  let f := fun y : E n => u (x+R • y)
  have hf := rescale hu x R
  have cf : Continuous f := hf.1.continuous
  have av : (∫ y in B n, f y) = volume.real (B n) * u x := by
    simpa [f,B] using ballMean hf 0 one_pos
  have bound : |∫ y in B n, f y * D ρ i (-y)| ≤ ∫ y in B n, f y * K := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (intB (by unfold D; fun_prop)).norm (intB (by fun_prop)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have le : ‖D ρ i (-y)‖ ≤ K := by
      refine ((fderiv ℝ ρ (-y)).le_opNorm (e i)).trans ?_
      simpa [e] using hK (-y) (by simpa [B] using (mem_closedBall.mp (ball_subset_closedBall hy)))
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ f y from hp _)]
    exact mul_le_mul_of_nonneg_left le (hp _)
  unfold f at bound
  rw [transfer hu x R i,abs_mul,abs_mul,abs_of_pos hR,abs_of_pos massPos,
    integral_mul_const] at bound
  change _ ≤ (∫ y in B n, f y) * K at bound
  rw [av] at bound
  have hm := massPos (n := n)
  apply le_of_mul_le_mul_left _ (mul_pos hR hm)
  rw [mul_assoc]
  refine bound.trans_eq ?_
  field_simp

/-- ana.pde.liouville.proof-by-derivatives. Send the radius to infinity in the
partial derivative bound, then reconstruct the differential in the coordinate basis. -/
theorem liouville {m : ℕ} (hm : 2 ≤ m) {v : E m → ℝ} (hv : harmonic v)
    (hb : BddBelow (range v)) : ∀ x y, v x = v y := by
  let : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨c,hc⟩ := hb
  let f := fun z => v z - c
  have hf : harmonic f := shift hv c
  obtain ⟨C,hC⟩ := estimate m
  have zero (x : E m) (i : Fin m) : D f i x = 0 := by
    have lim : Tendsto (fun R : ℝ => C / R * f x) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).mul_const (f x)
    exact abs_nonpos_iff.mp (ge_of_tendsto lim ((eventually_gt_atTop 0).mono
      fun R h => hC f hf (fun z => sub_nonneg.mpr (hc (mem_range_self z))) x i R h))
  have flat (x) : fderiv ℝ f x = 0 := by
    ext y
    rw [expandD]
    simp [← show ∀ i, D f i x = fderiv ℝ f x (e i) from fun i => rfl,zero]
  intro x y
  exact sub_left_inj.mp (is_const_of_fderiv_eq_zero (hf.1.differentiable (by decide)) flat x y)

end Arche.Lessons.Pde.LiouvilleDerivatives
