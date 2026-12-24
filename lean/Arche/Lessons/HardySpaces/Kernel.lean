import Arche.Lessons.HardySpaces.Means

/-! # The series of the Poisson kernel, and functionals on the continuous functions -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal Real

namespace Arche.Lessons.HardySpaces.Kernel
noncomputable section
open Series

/-- The continuous functions on the circle. -/
abbrev C := C(Circle, ℂ)

/-- The monomial `ζ^n`. -/
def mon (n : ℤ) : C := ⟨fun ζ => (ζ : ℂ) ^ n, cont_zpow n⟩

/-- The coefficients of the kernel. -/
def kn (z : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then z ^ n.toNat else conj z ^ (-n).toNat

lemma kn_nat (z : ℂ) (n : ℕ) : kn z n = z ^ n := by simp [kn]
lemma kn_neg (z : ℂ) (n : ℕ) : kn z (-n) = conj z ^ n := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [kn]
  · simp [kn, h.ne']

lemma norm_kn (z : ℂ) (n : ℤ) : ‖kn z n‖ = ‖z‖ ^ n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [kn_nat, kn_neg]

lemma sum_kn {z : ℂ} (hz : z ∈ D) : Summable fun n => ‖kn z n‖ := by
  have := summable_geometric_of_lt_one (norm_nonneg z) (mem_D.mp hz)
  exact Summable.of_nat_of_neg (by simpa [kn_nat] using this) (by simpa [kn_neg] using this)

/-- For `z = r ξ` the coefficient is `r^|n| ξ^n`. -/
lemma kn_polar (r : ℝ) (ξ : Circle) (n : ℤ) :
    kn (r * ξ) n = (r : ℂ) ^ n.natAbs * (ξ : ℂ) ^ n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [kn_nat, mul_pow]
  · rw [kn_neg]
    simp [mul_pow, ← Circle.coe_inv_eq_conj]

lemma closed {z : ℂ} (hz : z ∈ D) (ζ : Circle) :
    (1 - z * (ζ : ℂ)⁻¹)⁻¹ + conj z * ζ * (1 - conj z * ζ)⁻¹ = (P z ζ : ℂ) := by
  have h0 := Circle.coe_ne_zero ζ
  have u : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by rw [mul_conj, Circle.normSq_coe]; simp
  have n1 := sub_ne hz ζ
  have n2 : conj (ζ : ℂ) - conj z ≠ 0 := by rw [← map_sub]; exact (map_ne_zero _).mpr n1
  have e1 : 1 - z * (ζ : ℂ)⁻¹ = (ζ - z) * (ζ : ℂ)⁻¹ := by field_simp
  have e2 : 1 - conj z * ζ = (conj (ζ : ℂ) - conj z) * ζ := by linear_combination -u
  have e3 : (P z ζ : ℂ) = (1 - z * conj z) / ((ζ - z) * (conj (ζ : ℂ) - conj z)) := by
    rw [P, ← map_sub, mul_conj', mul_conj']; push_cast; rfl
  rw [e1, e2, e3, mul_inv, inv_inv, mul_inv]
  generalize conj (ζ : ℂ) = w at *
  generalize conj z = y at *
  generalize (ζ : ℂ) = x at *
  field_simp
  linear_combination u

/-- `P(z, ζ) = ∑ r^|n| ξ^n ζ^(-n)` for `z = r ξ`. -/
lemma pointwise {z : ℂ} (hz : z ∈ D) (ζ : Circle) :
    HasSum (fun n : ℤ => kn z n * (ζ : ℂ) ^ (-n)) (P z ζ : ℂ) := by
  have z1 := mem_D.mp hz
  have A : HasSum (fun n : ℕ => kn z n * (ζ : ℂ) ^ (-(n : ℤ))) (1 - z * (ζ : ℂ)⁻¹)⁻¹ := by
    have := hasSum_geometric_of_norm_lt_one (ξ := z * (ζ : ℂ)⁻¹) (by simpa using z1)
    simpa [kn_nat, mul_pow] using this
  have B : HasSum (fun n : ℕ => kn z (-((n : ℤ) + 1)) * (ζ : ℂ) ^ (-(-((n : ℤ) + 1))))
      (conj z * ζ * (1 - conj z * ζ)⁻¹) := by
    have := (hasSum_geometric_of_norm_lt_one (ξ := conj z * ζ) (by simpa using z1)).mul_left
      (conj z * ζ)
    refine this.congr_fun fun n => ?_
    have e := kn_neg z (n + 1)
    push_cast at e
    rw [e, neg_neg, ← pow_succ', mul_pow]
    norm_cast
  rw [← closed hz ζ]
  exact A.of_nat_of_neg_add_one B

/-- The Poisson kernel as a continuous function of `ζ`. -/
def Pc {z : ℂ} (hz : z ∈ D) : C := ⟨fun ζ => (P z ζ : ℂ), continuous_ofReal.comp (cont_P hz)⟩

lemma norm_mon (n : ℤ) : ‖mon n‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun ζ => (norm_zpow ζ n).le

/-- The series of the kernel converges uniformly. -/
lemma uniform {z : ℂ} (hz : z ∈ D) : HasSum (fun n : ℤ => kn z n • mon (-n)) (Pc hz) := by
  have s : Summable fun n : ℤ => kn z n • mon (-n) := by
    refine Summable.of_norm_bounded (sum_kn hz) fun n => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_mon _)
  convert s.hasSum using 1
  ext ζ
  exact (pointwise hz ζ).unique (hasSum_apply s.hasSum ζ)

/-- A continuous functional is applied to the kernel term by term. -/
lemma functional (Λ : C →L[ℂ] ℂ) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n : ℤ => kn z n * Λ (mon (-n))) (Λ (Pc hz)) := by
  simpa using Λ.hasSum (uniform hz)

/-- The functional `h ↦ ∫ h g dm`. -/
def byFun {g : Circle → ℂ} (hg : Integrable g m) : C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ ζ, h ζ * g ζ ∂m
      map_add' := fun h k => by
        have i := fun h : C => hg.bdd_mul (c := ‖h‖) h.continuous.aestronglyMeasurable
          (ae_of_all _ h.norm_coe_le_norm)
        simp only [add_apply, add_mul]
        exact integral_add (i h) (i k)
      map_smul' := fun c h => by
        simp only [smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul _ _ }
    (∫ ζ, ‖g ζ‖ ∂m) fun h => by
      change ‖∫ ζ, h ζ * g ζ ∂m‖ ≤ _
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hg.norm.mul_const _) (ae_of_all _ fun ζ => ?_)
      rw [norm_mul, mul_comm]
      gcongr
      exact h.norm_coe_le_norm ζ

instance (μ : ComplexMeasure Circle) : IsFiniteMeasure μ.variation := by
  refine isFiniteMeasure_of_le
    ((ComplexMeasure.re μ).totalVariation + (ComplexMeasure.im μ).totalVariation)
    (VectorMeasure.variation_le_of_forall_eNorm_le fun s _ => ?_)
  calc ‖μ s‖ₑ = ‖((ComplexMeasure.re μ s : ℝ) : ℂ) + (ComplexMeasure.im μ s : ℝ) * I‖ₑ := by
        congr 1; exact (re_add_im (μ s)).symm
    _ ≤ ‖((ComplexMeasure.re μ s : ℝ) : ℂ)‖ₑ + ‖((ComplexMeasure.im μ s : ℝ) : ℂ) * I‖ₑ := eNorm_add_le _ _
    _ = ‖ComplexMeasure.re μ s‖ₑ + ‖ComplexMeasure.im μ s‖ₑ := by simp [← ofReal_norm]
    _ ≤ _ := add_le_add (SignedMeasure.eNorm_le_totalVariation _ _)
        (SignedMeasure.eNorm_le_totalVariation _ _)

lemma cint_int (μ : ComplexMeasure Circle) (h : C) : μ.Integrable h :=
  Integrable.of_bound h.continuous.aestronglyMeasurable ‖h‖ (ae_of_all _ h.norm_coe_le_norm)

lemma norm_mul_le : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ

/-- `|∫ h dμ| ≤ ∫ |h| d|μ|`. -/
lemma cint_le (μ : ComplexMeasure Circle) (h : Circle → ℂ) :
    ‖cint μ h‖ ≤ ∫ ζ, ‖h ζ‖ ∂μ.variation :=
  (VectorMeasure.norm_integral_le_integral_norm).trans
    (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) norm_mul_le)

/-- The functional `h ↦ ∫ h dμ`. -/
def byMeas (μ : ComplexMeasure Circle) : C →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => cint μ h
      map_add' := fun h k => VectorMeasure.integral_add (cint_int μ h) (cint_int μ k)
      map_smul' := fun c h => by
        refine setToFun_smul _ (fun c s x => ?_) c _
        simp only [VectorMeasure.transpose, smul_eq_mul]
        exact mul_assoc c x (μ s) }
    (μ.variation.real univ) fun h => by
      refine (cint_le μ h).trans ?_
      calc ∫ ζ, ‖h ζ‖ ∂μ.variation ≤ ∫ _, ‖h‖ ∂μ.variation :=
            integral_mono (cint_int μ h).norm (integrable_const _) h.norm_coe_le_norm
        _ = _ := by simp

lemma byFun_mon {g : Circle → ℂ} (hg : Integrable g m) (n : ℤ) : byFun hg (mon (-n)) = coeff g n :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma byFun_P {g : Circle → ℂ} (hg : Integrable g m) {z : ℂ} (hz : z ∈ D) :
    byFun hg (Pc hz) = PI g z :=
  integral_congr_ae (ae_of_all _ fun _ => (real_smul).symm)

/-- The Poisson integral as a series. -/
lemma series_fun {g : Circle → ℂ} (hg : Integrable g m) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n : ℤ => kn z n * coeff g n) (PI g z) := by
  simpa only [byFun_mon, byFun_P] using functional (byFun hg) hz

lemma series_meas (μ : ComplexMeasure Circle) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n : ℤ => kn z n * cint μ (mon (-n))) (PM μ z) := functional (byMeas μ) hz

lemma total {z : ℂ} (hz : z ∈ D) : ∫ ζ, P z ζ ∂m = 1 := by
  have h := series_fun (integrable_const (1 : ℂ)) hz
  have c : ∀ n, coeff (fun _ => 1) n = if n = 0 then 1 else 0 := fun n => by
    simp only [coeff, one_mul, mono, neg_eq_zero]
  simp_rw [c, mul_ite, mul_zero] at h
  have h2 := h.unique (hasSum_ite_eq 0 _ |>.congr_fun fun n => by
    by_cases hn : n = 0
    · subst hn; rfl
    · simp [hn])
  have e : PI (fun _ => (1 : ℂ)) z = ((∫ ζ, P z ζ ∂m : ℝ) : ℂ) := by
    rw [PI, ← integral_complex_ofReal]; simp
  rw [e] at h2
  have h3 := h2.trans (show kn z 0 * 1 = ((1 : ℝ) : ℂ) by simp [kn])
  exact_mod_cast h3

/-- Step 1: `f(rz) = P[f_r](z)`. -/
lemma reproduce {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ D) : f (r * z) = PI (dil f r) z := by
  have S : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n => tc f n * z ^ n) (f z) := fun z hz => tc_sum hf hz
  have h := series_fun (cont_int (cont_dil hf.continuousOn hr)) hz
  simp_rw [coeff_dil S hr.1 hr.2] at h
  rw [← up_sum fun n hn => by rw [up_neg _ hn, mul_zero]] at h
  refine ((S (r * z) (rmem hr (mem_D.mp hz).le)).congr_fun fun n => ?_).unique h
  rw [up_nat, kn_nat]; ring

lemma smul_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Circle → E}
    (hg : Integrable g m) {z : ℂ} (hz : z ∈ D) : Integrable (fun ζ => P z ζ • g ζ) m := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_P hz).continuousOn
  exact hg.bdd_smul c (cont_P hz).aestronglyMeasurable (ae_of_all _ fun ζ => hc ζ (mem_univ ζ))

lemma re_PI {g : Circle → ℂ} (hg : Integrable g m) {z : ℂ} (hz : z ∈ D) :
    (PI g z).re = PI (fun ζ => (g ζ).re) z := by
  have := reCLM.integral_comp_comm (smul_int hg hz)
  simpa [PI] using this.symm

lemma reproduce_re {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ D) : (f (r * z)).re = PI (fun ζ => (dil f r ζ).re) z := by
  rw [reproduce hf hr hz, re_PI (cont_int (cont_dil hf.continuousOn hr)) hz]

end
end Arche.Lessons.HardySpaces.Kernel
