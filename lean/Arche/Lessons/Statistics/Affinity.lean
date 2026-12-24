import Arche.Lessons.Statistics.SharedB

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Statistics.Affinity
open SharedB

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ P₀ P₁ : Measure S} {p₀ p₁ : S → ℝ}

lemma dens_eq (h : Density μ P₀ p₀) : P₀ = μ.withDensity (fun x => ENNReal.ofReal (p₀ x)) := by
  ext A hA
  rw [h.law A hA, withDensity_apply _ hA]

lemma mass [IsProbabilityMeasure P₀] (h : Density μ P₀ p₀) :
    Integrable p₀ μ ∧ ∫ x, p₀ x ∂μ = 1 := by
  have e : ∫⁻ x, ENNReal.ofReal (p₀ x) ∂μ = 1 := by
    rw [← setLIntegral_univ, ← h.law _ MeasurableSet.univ, measure_univ]
  have i : Integrable p₀ μ := by
    refine ⟨h.meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h.nonneg), e]
    exact ENNReal.one_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h.nonneg)
    h.meas.aestronglyMeasurable, e, ENNReal.toReal_one]

lemma root_integrable [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) :
    Integrable (fun x => √(p₀ x * p₁ x)) μ := by
  apply ((mass h₀).1.add (mass h₁).1).mono'
    (h₀.meas.mul h₁.meas).sqrt.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  have a := h₀.nonneg x
  have b := h₁.nonneg x
  exact ⟨add_nonneg a b, by simp only [Pi.add_apply, Pi.mul_apply]; nlinarith [mul_nonneg a b]⟩

/-- The expanded square of the difference of the roots. -/
lemma square [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) :
    Integrable (fun x => (√(p₀ x) - √(p₁ x)) ^ 2) μ ∧
    ∫ x, (√(p₀ x) - √(p₁ x)) ^ 2 ∂μ = 2 - 2 * affinity μ p₀ p₁ := by
  have e : (fun x => (√(p₀ x) - √(p₁ x)) ^ 2) =
      fun x => p₀ x + p₁ x - 2 * √(p₀ x * p₁ x) := by
    funext x
    rw [Real.sqrt_mul (h₀.nonneg x)]
    nlinarith [Real.sq_sqrt (h₀.nonneg x), Real.sq_sqrt (h₁.nonneg x)]
  have i := root_integrable h₀ h₁
  rw [e]
  refine ⟨((mass h₀).1.add (mass h₁).1).sub (i.const_mul 2), ?_⟩
  rw [integral_sub (f := fun x => p₀ x + p₁ x) ((mass h₀).1.add (mass h₁).1) (i.const_mul 2),
    integral_add (mass h₀).1 (mass h₁).1, integral_const_mul, (mass h₀).2, (mass h₁).2, affinity]
  norm_num

/-- Step 1. The affinity lies between zero and one, and it is one only for equal laws. -/
lemma bounds [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [SigmaFinite μ]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) :
    0 ≤ affinity μ p₀ p₁ ∧ affinity μ p₀ p₁ ≤ 1 ∧ (affinity μ p₀ p₁ = 1 ↔ P₀ = P₁) := by
  have sq := square h₀ h₁
  have nn : 0 ≤ ∫ x, (√(p₀ x) - √(p₁ x)) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  refine ⟨integral_nonneg fun x => Real.sqrt_nonneg _, by linarith [sq.2], fun h => ?_, fun h => ?_⟩
  · have z : ∫ x, (√(p₀ x) - √(p₁ x)) ^ 2 ∂μ = 0 := by rw [sq.2, h]; norm_num
    have ae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) sq.1).mp z
    rw [dens_eq h₀, dens_eq h₁]
    apply withDensity_congr_ae
    filter_upwards [ae] with x hx
    have hx : √(p₀ x) - √(p₁ x) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hx
    rw [(Real.sqrt_inj (h₀.nonneg x) (h₁.nonneg x)).mp (sub_eq_zero.mp hx)]
  · have ae : (fun x => ENNReal.ofReal (p₀ x)) =ᵐ[μ] fun x => ENNReal.ofReal (p₁ x) := by
      apply (withDensity_eq_iff_of_sigmaFinite h₀.meas.ennreal_ofReal.aemeasurable
        h₁.meas.ennreal_ofReal.aemeasurable).mp
      rw [← dens_eq h₀, ← dens_eq h₁, h]
    rw [affinity, ← (mass h₀).2]
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [← (ENNReal.ofReal_eq_ofReal_iff (h₀.nonneg x) (h₁.nonneg x)).mp hx,
      Real.sqrt_mul_self (h₀.nonneg x)]

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}

omit [IsProbabilityMeasure P] in
/-- Step 2, first claim: the density of the true law never vanishes at the observations. -/
lemma positive (h₀ : Density μ P₀ p₀) (hX : Sample P P₀ X) :
    ∀ᵐ ω ∂P, ∀ i, 0 < p₀ (X i ω) := by
  rw [ae_all_iff]
  intro i
  have m : MeasurableSet {x | p₀ x = 0} := h₀.meas (measurableSet_singleton 0)
  have z : P₀ {x | p₀ x = 0} = 0 := by
    rw [h₀.law _ m, setLIntegral_congr_fun m (g := fun _ => 0)]
    · simp
    · intro x hx; simp [show p₀ x = 0 from hx]
  rw [← hX.law i, Measure.map_apply (hX.meas i) m] at z
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with ω hω
  exact lt_of_le_of_ne (h₀.nonneg _) (Ne.symm hω)

/-- Step 2, the mean of the root of one quotient. -/
lemma one [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) :
    Integrable (fun x => √(p₁ x / p₀ x)) P₀ ∧
    ∫ x, √(p₁ x / p₀ x) ∂P₀ = affinity μ p₀ p₁ := by
  have key (x : S) : (ENNReal.ofReal (p₀ x)).toReal • √(p₁ x / p₀ x) = √(p₀ x * p₁ x) := by
    rw [ENNReal.toReal_ofReal (h₀.nonneg x), smul_eq_mul]
    rcases (h₀.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [Real.sqrt_div (h₁.nonneg x), Real.sqrt_mul h.le]
      have s := Real.sqrt_pos.mpr h
      field_simp
      rw [Real.sq_sqrt h.le, mul_comm]
  constructor
  · rw [dens_eq h₀, integrable_withDensity_iff_integrable_smul' h₀.meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [key] using root_integrable h₀ h₁
  · rw [dens_eq h₀, integral_withDensity_eq_integral_toReal_smul h₀.meas.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [key, affinity]

omit [MeasurableSpace Ω] in
lemma ratio_nonneg (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (n : ℕ) (ω : Ω) :
    0 ≤ ratio p₀ p₁ X n ω :=
  Finset.prod_nonneg fun _ _ => div_nonneg (h₁.nonneg _) (h₀.nonneg _)

omit [IsProbabilityMeasure P] in
lemma ratio_measurable (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (hX : Sample P P₀ X) (n : ℕ) :
    Measurable (ratio p₀ p₁ X n) := by
  unfold ratio
  exact Finset.measurable_fun_prod _ fun i _ =>
    (h₁.meas.comp (hX.meas i)).div (h₀.meas.comp (hX.meas i))

/-- Step 2, the mean of the root of the product, by independence. -/
lemma mean [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (hX : Sample P P₀ X) (n : ℕ) :
    Integrable (fun ω => √(ratio p₀ p₁ X n ω)) P ∧
    ∫ ω, √(ratio p₀ p₁ X n ω) ∂P = affinity μ p₀ p₁ ^ n := by
  let g (x : S) := √(p₁ x / p₀ x)
  have mg : Measurable g := (h₁.meas.div h₀.meas).sqrt
  have e (ω : Ω) : √(ratio p₀ p₁ X n ω) = ∏ i : Fin n, g (X i ω) := by
    rw [ratio, Real.sqrt_prod _ fun i _ => div_nonneg (h₁.nonneg _) (h₀.nonneg _),
      ← Fin.prod_univ_eq_prod_range (fun i => g (X i ω))]
  have ind : iIndepFun (fun (i : Fin n) ω => g (X i ω)) P :=
    (hX.indep.precomp Fin.val_injective).comp (fun _ => g) fun _ => mg
  have i1 (i : ℕ) : Integrable (fun ω => g (X i ω)) P ∧ ∫ ω, g (X i ω) ∂P = affinity μ p₀ p₁ := by
    have o := one h₀ h₁
    rw [← hX.law i] at o
    exact ⟨(integrable_map_measure mg.aestronglyMeasurable (hX.meas i).aemeasurable).mp o.1,
      (integral_map (hX.meas i).aemeasurable mg.aestronglyMeasurable).symm.trans o.2⟩
  simp only [e]
  constructor
  · have j := (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n => (mg.comp (hX.meas i)).aemeasurable).mp ind
    have k : Integrable (fun x : Fin n → ℝ => ∏ i, x i)
        (Measure.pi fun i : Fin n => P.map fun ω => g (X i ω)) :=
      Integrable.fintype_prod (f := fun _ x => x) fun i =>
        (integrable_map_measure aestronglyMeasurable_id (mg.comp (hX.meas i)).aemeasurable).mpr
          (i1 i).1
    replace k := j.symm ▸ k
    exact k.comp_measurable (Measurable.of_eval fun i : Fin n => mg.comp (hX.meas i))
  · rw [ind.integral_fun_prod_eq_prod_integral fun i => (i1 i).1.aestronglyMeasurable]
    simp [i1]

/-- Step 2, the bound for the chance of a large quotient. -/
lemma tail [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (hX : Sample P P₀ X) (n : ℕ)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ ratio p₀ p₁ X n ω} ≤ affinity μ p₀ p₁ ^ n / √c := by
  have m : MeasurableSet {ω | c ≤ ratio p₀ p₁ X n ω} :=
    measurableSet_le measurable_const (ratio_measurable h₀ h₁ hX n)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hc), ← (mean h₀ h₁ hX n).2, ← smul_eq_mul,
    ← integral_indicator_const _ m]
  apply integral_mono ((integrable_const _).indicator m) (mean h₀ h₁ hX n).1
  intro ω
  by_cases h : ω ∈ {ω | c ≤ ratio p₀ p₁ X n ω}
  · simpa only [Set.indicator_of_mem h] using Real.sqrt_le_sqrt h
  · simpa only [Set.indicator_of_notMem h] using Real.sqrt_nonneg _

/-- Step 3. The sum of the roots has a finite mean, so the roots tend to zero. -/
lemma vanish [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [SigmaFinite μ]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (hX : Sample P P₀ X) (ne : P₀ ≠ P₁) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ratio p₀ p₁ X n ω) atTop (𝓝 0) := by
  obtain ⟨r0, r1, r⟩ := bounds h₀ h₁
  have lt : affinity μ p₀ p₁ < 1 := lt_of_le_of_ne r1 (mt r.mp ne)
  have mr (n : ℕ) : Measurable fun ω => ENNReal.ofReal √(ratio p₀ p₁ X n ω) :=
    (ratio_measurable h₀ h₁ hX n).sqrt.ennreal_ofReal
  have fin : ∫⁻ ω, ∑' n, ENNReal.ofReal √(ratio p₀ p₁ X n ω) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => (mr n).aemeasurable]
    have e (n : ℕ) : ∫⁻ ω, ENNReal.ofReal √(ratio p₀ p₁ X n ω) ∂P =
        ENNReal.ofReal (affinity μ p₀ p₁ ^ n) := by
      rw [← (mean h₀ h₁ hX n).2, ofReal_integral_eq_lintegral_ofReal (mean h₀ h₁ hX n).1
        (Eventually.of_forall fun _ => Real.sqrt_nonneg _)]
    simp only [e]
    exact (summable_geometric_of_lt_one r0 lt).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum mr) fin] with ω hω
  have t := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have t' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  have t2 := t'.pow 2
  simp only [Function.comp_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (ratio_nonneg h₀ h₁ _ ω)] at t2
  simpa using t2

/-- prob.statistics.affinity.proof. Parts (a) and (b), by the square of the difference of the
roots, the mean of the root and the convergent series of the roots. -/
theorem affinity_bounds [SigmaFinite μ] [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : Density μ P₀ p₀) (h₁ : Density μ P₁ p₁) (hX : Sample P P₀ X) :
    (0 ≤ affinity μ p₀ p₁ ∧ affinity μ p₀ p₁ ≤ 1 ∧ (affinity μ p₀ p₁ = 1 ↔ P₀ = P₁)) ∧
    (∀ᵐ ω ∂P, ∀ i, 0 < p₀ (X i ω)) ∧
    (∀ n, Integrable (fun ω => √(ratio p₀ p₁ X n ω)) P ∧
      ∫ ω, √(ratio p₀ p₁ X n ω) ∂P = affinity μ p₀ p₁ ^ n) ∧
    (∀ n, ∀ c : ℝ, 0 < c →
      P.real {ω | c ≤ ratio p₀ p₁ X n ω} ≤ affinity μ p₀ p₁ ^ n / √c) ∧
    (P₀ ≠ P₁ → ∀ᵐ ω ∂P, Tendsto (fun n => ratio p₀ p₁ X n ω) atTop (𝓝 0)) :=
  ⟨bounds h₀ h₁, positive h₀ hX, mean h₀ h₁ hX, fun n _ => tail h₀ h₁ hX n, vanish h₀ h₁ hX⟩

end Arche.Lessons.Statistics.Affinity
