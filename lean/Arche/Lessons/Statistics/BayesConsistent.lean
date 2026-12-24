import Arche.Lessons.Statistics.Affinity

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.BayesConsistent
open SharedB

variable {Ω S Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype Θ] [DecidableEq Θ]

/-- The posterior weight of `θ` after the first `n` observations. -/
def posterior (w : Θ → ℝ) (p : Θ → S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (θ : Θ) (ω : Ω) : ℝ :=
  w θ * (∏ i ∈ Finset.range n, p θ (X i ω)) / ∑ η, w η * ∏ i ∈ Finset.range n, p η (X i ω)

/-- The weighted sum of the quotients of the other parameters. -/
def rivals (w : Θ → ℝ) (p : Θ → S → ℝ) (X : ℕ → Ω → S) (θ₀ : Θ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ θ ∈ Finset.univ.erase θ₀, w θ / w θ₀ * ratio (p θ₀) (p θ) X n ω

omit [MeasurableSpace Ω] [MeasurableSpace S] in
/-- Step 1. Divide the numerator and the denominator by the numerator. -/
lemma weight {w : Θ → ℝ} {p : Θ → S → ℝ} {X : ℕ → Ω → S} {θ₀ : Θ} (hw : 0 < w θ₀) {ω : Ω}
    (pos : ∀ i, 0 < p θ₀ (X i ω)) (n : ℕ) :
    posterior w p X n θ₀ ω = 1 / (1 + rivals w p X θ₀ n ω) := by
  have num : 0 < w θ₀ * ∏ i ∈ Finset.range n, p θ₀ (X i ω) :=
    mul_pos hw (Finset.prod_pos fun i _ => pos i)
  have e : ∑ η, w η * ∏ i ∈ Finset.range n, p η (X i ω) =
      (w θ₀ * ∏ i ∈ Finset.range n, p θ₀ (X i ω)) * (1 + rivals w p X θ₀ n ω) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ₀), mul_add, mul_one, rivals, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro θ _
    rw [ratio, Finset.prod_div_distrib]
    have := (Finset.prod_pos fun i (_ : i ∈ Finset.range n) => pos i).ne'
    field_simp
  rw [posterior, e, div_mul_eq_div_div, div_self num.ne']

/-- The elementary inequality of step 2. -/
lemma split {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ j ∈ s, 0 ≤ u j) :
    (∑ j ∈ s, u j) / (1 + ∑ j ∈ s, u j) ≤ ∑ j ∈ s, √(u j) := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j hj
  have uj := hu j hj
  have le : u j ≤ ∑ j ∈ s, u j := Finset.single_le_sum hu hj
  calc u j / (1 + ∑ j ∈ s, u j) ≤ u j / (1 + u j) := by gcongr
    _ ≤ √(u j) := by
      rw [div_le_iff₀ (by positivity)]
      have h := Real.sq_sqrt uj
      have r := Real.sqrt_nonneg (u j)
      nlinarith [mul_nonneg r (sq_nonneg (√(u j) - 1)), mul_nonneg r r]

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [SigmaFinite μ]
  {L : Θ → Measure S} [∀ θ, IsProbabilityMeasure (L θ)] {p : Θ → S → ℝ} {w : Θ → ℝ}
  {X : ℕ → Ω → S} {θ₀ : Θ}

/-- Step 2, the convergence. -/
lemma converge (hp : ∀ θ, Density μ (L θ) (p θ)) (hw : 0 < w θ₀)
    (ne : ∀ θ, θ ≠ θ₀ → L θ ≠ L θ₀) (hX : Sample P (L θ₀) X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => posterior w p X n θ₀ ω) atTop (𝓝 1) := by
  have all : ∀ᵐ ω ∂P, ∀ θ, θ ≠ θ₀ →
      Tendsto (fun n => ratio (p θ₀) (p θ) X n ω) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro θ
    by_cases h : θ = θ₀
    · exact Eventually.of_forall fun _ k => (k h).elim
    · filter_upwards [(Affinity.affinity_bounds (hp θ₀) (hp θ) hX).2.2.2.2 (ne θ h).symm] with ω k _
      exact k
  filter_upwards [all, (Affinity.affinity_bounds (hp θ₀) (hp θ₀) hX).2.1] with ω h pos
  have u : Tendsto (fun n => rivals w p X θ₀ n ω) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.erase θ₀) fun θ hθ =>
      (h θ (Finset.ne_of_mem_erase hθ)).const_mul (w θ / w θ₀)
    simpa [rivals] using this
  have v := (tendsto_const_nhds (x := (1:ℝ))).div (u.const_add 1) (by norm_num)
  simpa only [weight hw pos, add_zero, div_one, Pi.div_def] using v

omit [DecidableEq Θ] [IsProbabilityMeasure P] [SigmaFinite μ] [∀ θ, IsProbabilityMeasure (L θ)] in
lemma posterior_measurable (hp : ∀ θ, Density μ (L θ) (p θ)) (hX : Sample P (L θ₀) X) (n : ℕ)
    (θ : Θ) : Measurable (posterior w p X n θ) := by
  have m (η : Θ) : Measurable fun ω => w η * ∏ i ∈ Finset.range n, p η (X i ω) :=
    (Finset.measurable_fun_prod _ fun i _ => (hp η).meas.comp (hX.meas i)).const_mul _
  exact (m θ).div (Finset.measurable_fun_sum _ fun η _ => m η)

/-- Step 2, the bound of the mean. -/
lemma speed (hp : ∀ θ, Density μ (L θ) (p θ)) (w0 : ∀ θ, 0 ≤ w θ) (hw : 0 < w θ₀)
    (hX : Sample P (L θ₀) X) (n : ℕ) :
    Integrable (fun ω => 1 - posterior w p X n θ₀ ω) P ∧
    ∫ ω, (1 - posterior w p X n θ₀ ω) ∂P ≤
      ∑ θ ∈ Finset.univ.erase θ₀, √(w θ / w θ₀) * affinity μ (p θ₀) (p θ) ^ n := by
  have root (θ : Θ) := (Affinity.affinity_bounds (hp θ₀) (hp θ) hX).2.2.1 n
  have int : Integrable (fun ω => ∑ θ ∈ Finset.univ.erase θ₀,
      √(w θ / w θ₀) * √(ratio (p θ₀) (p θ) X n ω)) P :=
    integrable_finsetSum _ fun θ _ => (root θ).1.const_mul _
  have est : ∀ᵐ ω ∂P, 0 ≤ 1 - posterior w p X n θ₀ ω ∧ 1 - posterior w p X n θ₀ ω ≤
      ∑ θ ∈ Finset.univ.erase θ₀, √(w θ / w θ₀) * √(ratio (p θ₀) (p θ) X n ω) := by
    filter_upwards [(Affinity.affinity_bounds (hp θ₀) (hp θ₀) hX).2.1] with ω pos
    have t (θ : Θ) : 0 ≤ w θ / w θ₀ * ratio (p θ₀) (p θ) X n ω :=
      mul_nonneg (div_nonneg (w0 θ) hw.le) (Affinity.ratio_nonneg (hp θ₀) (hp θ) n ω)
    have u : 0 ≤ rivals w p X θ₀ n ω := Finset.sum_nonneg fun θ _ => t θ
    have e : 1 - posterior w p X n θ₀ ω =
        rivals w p X θ₀ n ω / (1 + rivals w p X θ₀ n ω) := by
      rw [weight hw pos]; field_simp; ring
    rw [e]
    refine ⟨by positivity, (split _ _ fun θ _ => t θ).trans_eq ?_⟩
    exact Finset.sum_congr rfl fun θ _ => Real.sqrt_mul (div_nonneg (w0 θ) hw.le) _
  refine ⟨int.mono' ((measurable_const.sub (posterior_measurable hp hX n θ₀)).aestronglyMeasurable)
    (est.mono fun ω h => by rw [Real.norm_of_nonneg h.1]; exact h.2), ?_⟩
  apply (integral_mono_of_nonneg (est.mono fun _ h => h.1) int (est.mono fun _ h => h.2)).trans_eq
  rw [integral_finsetSum _ fun θ _ => (root θ).1.const_mul _]
  simp only [integral_const_mul, (root _).2]

omit [DecidableEq Θ] in
/-- The second remark of the statement: equal laws keep the quotient of their weights. -/
lemma equal (hp : ∀ θ, Density μ (L θ) (p θ)) (hX : Sample P (L θ₀) X) {θ : Θ}
    (h : L θ = L θ₀) (hw : 0 < w θ₀) (w0 : ∀ θ, 0 ≤ w θ) :
    ∀ᵐ ω ∂P, ∀ n, posterior w p X n θ ω / posterior w p X n θ₀ ω = w θ / w θ₀ := by
  have ae : (fun x => ENNReal.ofReal (p θ x)) =ᵐ[μ] fun x => ENNReal.ofReal (p θ₀ x) := by
    apply (withDensity_eq_iff_of_sigmaFinite (hp θ).meas.ennreal_ofReal.aemeasurable
      (hp θ₀).meas.ennreal_ofReal.aemeasurable).mp
    rw [← Affinity.dens_eq (hp θ), ← Affinity.dens_eq (hp θ₀), h]
  have ac : L θ₀ ≪ μ := by
    rw [Affinity.dens_eq (hp θ₀)]; exact withDensity_absolutelyContinuous _ _
  have same : ∀ᵐ ω ∂P, ∀ i, p θ (X i ω) = p θ₀ (X i ω) := by
    rw [ae_all_iff]
    intro i
    have a := ac.ae_le ae
    rw [← hX.law i] at a
    filter_upwards [ae_of_ae_map (hX.meas i).aemeasurable a] with ω hω
    exact (ENNReal.ofReal_eq_ofReal_iff ((hp θ).nonneg _) ((hp θ₀).nonneg _)).mp hω
  filter_upwards [same, (Affinity.affinity_bounds (hp θ₀) (hp θ₀) hX).2.1] with ω s pos n
  have q : 0 < ∏ i ∈ Finset.range n, p θ₀ (X i ω) := Finset.prod_pos fun i _ => pos i
  have d : 0 < ∑ η, w η * ∏ i ∈ Finset.range n, p η (X i ω) :=
    Finset.sum_pos' (fun η _ => mul_nonneg (w0 η) (Finset.prod_nonneg fun i _ => (hp η).nonneg _))
      ⟨θ₀, Finset.mem_univ _, mul_pos hw q⟩
  rw [posterior, posterior, Finset.prod_congr rfl fun i _ => s i]
  field_simp

omit [SigmaFinite μ] [IsProbabilityMeasure P] in
/-- prob.statistics.bayes-consistent.proof. The posterior weight of the true parameter tends to
one with the stated speed. The last two parts are the remarks that both conditions are needed. -/
theorem consistent [SigmaFinite μ] [IsProbabilityMeasure P]
    (hp : ∀ θ, Density μ (L θ) (p θ)) (w0 : ∀ θ, 0 ≤ w θ) (_w1 : ∑ θ, w θ = 1)
    (hX : Sample P (L θ₀) X) :
    (0 < w θ₀ → (∀ θ, θ ≠ θ₀ → L θ ≠ L θ₀) →
      (∀ᵐ ω ∂P, Tendsto (fun n => posterior w p X n θ₀ ω) atTop (𝓝 1)) ∧
      (∀ θ, θ ≠ θ₀ → affinity μ (p θ₀) (p θ) < 1) ∧
      ∀ n, Integrable (fun ω => 1 - posterior w p X n θ₀ ω) P ∧
        ∫ ω, (1 - posterior w p X n θ₀ ω) ∂P ≤
          ∑ θ ∈ Finset.univ.erase θ₀, √(w θ / w θ₀) * affinity μ (p θ₀) (p θ) ^ n) ∧
    (w θ₀ = 0 → ∀ n ω, posterior w p X n θ₀ ω = 0) ∧
    (0 < w θ₀ → ∀ θ, L θ = L θ₀ →
      ∀ᵐ ω ∂P, ∀ n, posterior w p X n θ ω / posterior w p X n θ₀ ω = w θ / w θ₀) := by
  refine ⟨fun hw ne => ⟨converge hp hw ne hX, fun θ h => ?_, speed hp w0 hw hX⟩,
    fun h n ω => by simp [posterior, h], fun hw θ h => equal hp hX h hw w0⟩
  obtain ⟨_, a, b⟩ := (Affinity.affinity_bounds (hp θ₀) (hp θ) hX).1
  exact lt_of_le_of_ne a (mt b.mp (ne θ h).symm)

end Arche.Lessons.Statistics.BayesConsistent
