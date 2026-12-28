import Arche.Lessons.Astra.AnaEndsTwoEnds3.Shared
import Arche.Lessons.FredholmOperators.HilbertSchmidt
import Arche.Lessons.HilbertSpaces.KernelOperator

/-! # The hanging chain, square integrals of the two kernels -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Kernel

open Set Filter Topology MeasureTheory Shared intervalIntegral

open Arche.Lessons.HilbertSpaces.KernelOperator Arche.Lessons.FredholmOperators.HilbertSchmidt
open scoped ComplexConjugate InnerProductSpace Real

lemma aeJ : ∀ᵐ x ∂μ, x ∈ J := by
  rw [μ, K, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioc

lemma FTC {f g : ℝ → ℝ} (hc : ContinuousOn f K)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ g x) :
    Integrable g μ ∧ ∫ x, g x ∂μ = f 1 - f 0 := by
  have i := integrableOn_deriv_of_nonneg hc hd hp
  have z : (0:ℝ) ≤ 1 := zero_le_one
  rw [μ, K, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_of_le z]
  exact ⟨i, integral_eq_sub_of_hasDerivAt_of_le z hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le z).mpr i)⟩

lemma log_sq : Integrable (fun x ↦ Real.log x ^ 2) μ ∧
    ∫ x, Real.log x ^ 2 ∂μ = 2 := by
  have c := Real.continuous_mul_log
  have q : ContinuousOn (fun x ↦ x * Real.log x ^ 2) K := by
    refine (((c.comp Real.continuous_sqrt).const_mul 2).pow 2).continuousOn.congr ?_
    intro x hx
    dsimp
    rw [Real.log_sqrt hx.1, mul_pow, mul_pow, Real.sq_sqrt hx.1]
    ring
  let f (x : ℝ) := x * Real.log x ^ 2 - 2 * (x * Real.log x) + 2 * x
  have cf : ContinuousOn f K :=
    (q.sub (c.const_mul 2).continuousOn).add (continuous_id'.const_mul 2).continuousOn
  have d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (Real.log x ^ 2) x := by
    intro x hx
    have X := hasDerivAt_id' x
    have L := Real.hasDerivAt_log hx.1.ne'
    convert ((X.mul (L.pow 2)).sub ((X.mul L).const_mul 2)).add (X.const_mul 2) using 1
    have := hx.1
    dsimp
    field_simp
    ring
  simpa [f] using FTC cf d (fun _ _ ↦ sq_nonneg _)

lemma moment : Integrable (fun x ↦ x * Real.log x ^ 2) μ ∧
    ∫ x, x * Real.log x ^ 2 ∂μ = 1/4 := by
  let f (x : ℝ) := (x * Real.log x)^2 / 2 - x * (x * Real.log x) / 2 + x^2 / 4
  have c := Real.continuous_mul_log
  have cf : Continuous f :=
    (((c.pow 2).div_const 2).sub ((continuous_id'.mul c).div_const 2)).add
      ((continuous_id'.pow 2).div_const 4)
  have d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (x * Real.log x ^ 2) x := by
    intro x hx
    have X := hasDerivAt_id' x
    have Q := X.mul (Real.hasDerivAt_log hx.1.ne')
    convert (((Q.pow 2).div_const 2).sub ((X.mul Q).div_const 2)).add
      ((X.pow 2).div_const 4) using 1
    have := hx.1
    dsimp
    field_simp
    ring
  simpa [f] using FTC cf.continuousOn d (fun x hx ↦ mul_nonneg hx.1.le (sq_nonneg _))

def tri (f : ℝ → ℝ) (p : ℝ × ℝ) := if p.1 < p.2 then f p.2 else 0

lemma triangle {f : ℝ → ℝ} (m : Measurable f) (s : ∀ x ∈ J, 0 ≤ f x)
    (i : Integrable (fun x ↦ x * f x) μ) :
    Integrable (tri f) (μ.prod μ) ∧ (∫ p, tri f p ∂μ.prod μ) = ∫ y, y * f y ∂μ := by
  have h (y : ℝ) : (fun x ↦ tri f (x,y)) = (Iio y).indicator (fun _ ↦ f y) := by
    ext x
    simp [tri,indicator]
  have v (y : ℝ) (hy : y ∈ J) : (∫ x, tri f (x,y) ∂μ) = y * f y := by
    have e : Iio y ∩ K = Ico 0 y := by
      ext x
      simp only [mem_inter_iff, mem_Iio, K, mem_Icc, mem_Ico]
      exact ⟨fun a ↦ ⟨a.2.1,a.1⟩,fun a ↦ ⟨a.2,a.1,a.2.le.trans hy.2⟩⟩
    rw [h, MeasureTheory.integral_indicator measurableSet_Iio, μ, Measure.restrict_restrict measurableSet_Iio,
      e, setIntegral_const, Real.volume_real_Ico, sub_zero, max_eq_left hy.1.le, smul_eq_mul]
  have j : Integrable (tri f) (μ.prod μ) := by
    have u : Measurable (tri f) := Measurable.ite
      (measurableSet_lt measurable_fst measurable_snd) (m.comp measurable_snd) measurable_const
    refine (integrable_prod_iff' u.aestronglyMeasurable).mpr ⟨?_,i.congr ?_⟩
    · exact ae_of_all _ fun y ↦ by
        rw [h]
        exact (integrable_const _).indicator measurableSet_Iio
    filter_upwards [aeJ] with y hy
    refine (v y hy).symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    exact (Real.norm_of_nonneg (by simp only [tri]; split; exact s y hy; exact le_rfl)).symm
  exact ⟨j, (integral_prod_symm _ j).trans (integral_congr_ae (aeJ.mono v))⟩


def G (p : ℝ × ℝ) : ℂ := ↑(-Real.log (max p.1 p.2))
def k (p : ℝ × ℝ) : ℂ := if p.1 < p.2 then ↑((√p.2)⁻¹) else 0

lemma off : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact ae_of_all _ fun x ↦ ae_iff.mpr (by
    change μ {y : ℝ | ¬ (x ≠ y)} = 0
    rw [show {y : ℝ | ¬ (x ≠ y)} = {x} by ext; simp [eq_comm]]
    exact measure_singleton _)

lemma sq_G : MemLp G 2 (μ.prod μ) ∧ (∫ p, ‖G p‖^2 ∂μ.prod μ) = 1/2 := by
  let f x := Real.log x ^ 2
  obtain ⟨i,v⟩ := triangle (f := f) (by unfold f; fun_prop) (fun _ _ ↦ sq_nonneg _) moment.1
  have e : (fun p ↦ ‖G p‖^2) =ᵐ[μ.prod μ] (tri f + tri f ∘ Prod.swap) := by
    filter_upwards [off] with p hp
    rcases lt_or_gt_of_ne hp with h|h
    · simp [G,tri,f,max_eq_right h.le,h,not_lt.mpr h.le,Real.norm_eq_abs]
    simp [G,tri,f,max_eq_left h.le,h,not_lt.mpr h.le,Real.norm_eq_abs]
  have m : Measurable G := by unfold G; fun_prop
  refine ⟨(memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
    ((i.add i.swap).congr e.symm),?_⟩
  rw [integral_congr_ae e]
  simp only [Pi.add_apply,integral_add i i.swap]
  simp only [Function.comp_apply, integral_prod_swap, v]
  change (∫ y, y * Real.log y ^ 2 ∂μ) + _ = _
  unfold f
  rw [moment.2]
  norm_num

lemma sq_k : MemLp k 2 (μ.prod μ) ∧ (∫ p, ‖k p‖^2 ∂μ.prod μ) = 1 := by
  have e1 : (fun y : ℝ ↦ y * y⁻¹) =ᵐ[μ] fun _ ↦ (1:ℝ) :=
    aeJ.mono fun y hy ↦ mul_inv_cancel₀ hy.1.ne'
  obtain ⟨i,v⟩ := triangle (f := fun x ↦ x⁻¹) (by fun_prop)
    (fun _ hx ↦ inv_nonneg.mpr hx.1.le) ((integrable_const _).congr e1.symm)
  have e : (fun p ↦ ‖k p‖^2) =ᵐ[μ.prod μ] tri (fun x ↦ x⁻¹) := by
    have j : ∀ᵐ p ∂μ.prod μ, p.2 ∈ J :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr (ae_of_all _ fun _ ↦ aeJ)
    filter_upwards [j] with p hp
    by_cases h : p.1 < p.2
    · simp [k,tri,h,Real.norm_eq_abs,inv_pow,Real.sq_sqrt hp.1.le]
    simp [k,tri,h]
  have m : Measurable k := Measurable.ite
    (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
  refine ⟨(memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
    (i.congr e.symm),?_⟩
  rw [integral_congr_ae e,v,integral_congr_ae e1]
  simp [μ,K,Real.volume_real_Icc]

lemma norm_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ}
    (m : MemLp f 2 ν) : ‖m.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ (_root_.integral_ofReal (𝕜 := ℂ) (μ := ν) (f := fun x ↦ ‖f x‖^2))
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (m.toLp f)).symm.trans (by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [m.coeFn_toLp] with x h
    rw [h]
    change _ = ((‖f x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _)


lemma hs {g : ℝ × ℝ → ℂ} (m : MemLp g 2 (μ.prod μ)) :
    IsHS (op g m) ∧ hsNorm (op g m)^2 = ∫ p, ‖g p‖^2 ∂μ.prod μ := by
  obtain ⟨L,⟨a,b,c⟩,_⟩ := partC (m.toLp g)
  have eq : op g m = L := ContinuousLinearMap.ext fun f ↦ Lp.ext
    ((op_apply m f).trans ((value_congr m.coeFn_toLp.symm f).trans (a f).symm))
  rw [eq,c,norm_sq m]
  exact ⟨b,rfl⟩

def T : H →L[ℂ] H := op G sq_G.1
def A : H →L[ℂ] H := op k sq_k.1

theorem compact : IsCompactOperator T := (hs sq_G.1).1.isCompact

theorem symmT (f g : H) : ⟪g,T f⟫_ℂ = ⟪T g,f⟫_ℂ :=
  symmetric sq_G.1 (ae_of_all _ fun p ↦ by simp [G,max_comm]) f g

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Kernel
