import Mathlib

namespace Arche.Lessons.HilbertSpaces.IntegralOperators
open MeasureTheory Filter
open scoped ComplexConjugate
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : X × X → ℂ} {f g : X → ℂ}

omit [IsFiniteMeasure μ] in
private lemma cs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖^2 ≤ (∫ x, ‖f x‖^2 ∂μ) * ∫ x, ‖g x‖^2 ∂μ := by
  have b := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa using hf.norm : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ)
      (by simpa using hg.norm : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) μ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at b
  have e := norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  simp only [norm_mul] at e
  have h := pow_le_pow_left₀ (norm_nonneg _) (e.trans b) 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h

/-- ana.hilbert.integral-operators.proof, step 1 on measurable representatives. -/
theorem estimate (hk : MemLp k 2 (μ.prod μ)) (hf : MemLp f 2 μ) :
    let T := fun s => ∫ t, k (s,t) * f t ∂μ
    MemLp T 2 μ ∧ (∫ s, ‖T s‖^2 ∂μ) ≤
      (∫ z, ‖k z‖^2 ∂μ.prod μ) * ∫ t, ‖f t‖^2 ∂μ := by
  intro T
  have sq := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have meas : AEStronglyMeasurable T μ :=
    (hk.integrable_mul (hf.comp_snd μ)).integral_prod_left.aestronglyMeasurable
  have pt : ∀ᵐ s ∂μ, ‖T s‖^2 ≤ (∫ t, ‖k (s,t)‖^2 ∂μ) * ∫ t, ‖f t‖^2 ∂μ := by
    filter_upwards [sq.prod_right_ae, hk.aestronglyMeasurable.prodMk_left] with s hs hm
    exact cs ((memLp_two_iff_integrable_sq_norm hm).mpr hs) hf
  have major := sq.integral_prod_left.mul_const (∫ t, ‖f t‖^2 ∂μ)
  have int : Integrable (fun s => ‖T s‖^2) μ := by
    apply major.mono' (by simpa only [pow_two, Pi.mul_def] using meas.norm.mul meas.norm)
    filter_upwards [pt] with s h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖T s‖)]
    exact h
  refine ⟨(memLp_two_iff_integrable_sq_norm meas).mpr int, ?_⟩
  rw [integral_prod _ sq, ← integral_mul_const]
  exact integral_mono_ae int major pt

/-- ana.hilbert.integral-operators.proof, step 3. Fubini for the Hermitian kernel. -/
theorem symmetry (hk : MemLp k 2 (μ.prod μ)) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hs : ∀ᵐ z ∂μ.prod μ, k z.swap = conj (k z)) :
    (∫ s, (∫ t, k (s,t) * f t ∂μ) * conj (g s) ∂μ) =
      ∫ t, f t * conj (∫ s, k (t,s) * g s ∂μ) ∂μ := by
  have pair : MemLp (fun z : X × X => g z.1 * f z.2) 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hg.comp_fst μ).aestronglyMeasurable.mul (hf.comp_snd μ).aestronglyMeasurable)).mpr
    simpa only [Pi.mul_apply, norm_mul, mul_pow] using
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).mul_prod
        ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  let F := fun z : X × X => k z * f z.2 * conj (g z.1)
  have hi : Integrable F (μ.prod μ) := by
    apply (hk.integrable_mul pair).norm.mono'
    · exact (hk.aestronglyMeasurable.mul (hf.comp_snd μ).aestronglyMeasurable).mul
        (continuous_star.comp_aestronglyMeasurable (hg.comp_fst μ).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro z
      simp only [F, Pi.mul_apply, norm_mul, RCLike.norm_conj]
      exact le_of_eq (by ring)
  calc
    _ = ∫ z, F z ∂μ.prod μ := by
      rw [integral_prod _ hi]
      simp only [F, integral_mul_const]
    _ = ∫ z, f z.2 * conj (k z.swap * g z.1) ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hs] with z hz
      simp [F, hz]
      ring
    _ = _ := by
      have h : Integrable (fun z => f z.2 * conj (k z.swap * g z.1)) (μ.prod μ) := by
        apply hi.congr
        filter_upwards [hs] with z hz
        simp [F, hz]
        ring
      rw [integral_prod_symm _ h]
      simp only [Prod.swap_prod_mk, integral_const_mul, integral_conj]
end Arche.Lessons.HilbertSpaces.IntegralOperators
