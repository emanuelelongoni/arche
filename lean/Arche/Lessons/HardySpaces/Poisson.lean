import Arche.Lessons.HardySpaces.Approach

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Poisson
noncomputable section
open Series Kernel Radial Approach

variable {r : ℝ}

/-! ### Step 4: complex measures -/

/-- `P[h]_r` as a continuous function. -/
def sm (h : C) (hr : r ∈ Ico (0 : ℝ) 1) : C := ⟨dil (PI h) r, cont_PI (cont_int h.continuous) hr⟩

/-- `ζ ↦ P(r ζ, ·)`, a continuous map into the continuous functions. -/
def fam (hr : r ∈ Ico (0 : ℝ) 1) : C(Circle, C) :=
  ContinuousMap.curry ⟨fun x => (P (r * x.1) x.2 : ℂ), continuous_ofReal.comp (joint hr)⟩

/-- Fubini and the symmetry of the kernel, for any continuous functional: with
`Λ h = ∫ h dμ` this is `∫ h u_r dm = ∫ P[h]_r dμ`. -/
lemma fubini (Λ : C →L[ℂ] ℂ) (h : C) (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ, h ζ * Λ (Pc (rcirc hr ζ)) ∂m = Λ (sm h hr) := by
  have i : Integrable (fun ζ => h ζ • fam hr ζ) m :=
    cont_int (h.continuous.smul (fam hr).continuous)
  have e1 : ∀ ζ, h ζ * Λ (Pc (rcirc hr ζ)) = Λ (h ζ • fam hr ζ) := fun ζ => by
    rw [map_smul, smul_eq_mul]; rfl
  simp only [e1]
  rw [Λ.integral_comp_comm i]
  congr 1
  ext ξ
  rw [ContinuousMap.integral_apply i]
  change _ = ∫ ζ, P (r * ξ) ζ • h ζ ∂m
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change h ζ * (P (r * ζ) ξ : ℂ) = P (r * ξ) ζ • h ζ
  rw [P_symm r ζ ξ, real_smul, mul_comm]

open Classical in
lemma sm_lim (Λ : C →L[ℂ] ℂ) (h : C) :
    Tendsto (fun r : ℝ => ∫ ζ, h ζ * Λ (if hz : (r : ℂ) * ζ ∈ D then Pc hz else 0) ∂m) (𝓝[<] 1)
      (𝓝 (Λ h)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, uniform_lim h
    (by positivity : 0 < ε / 2 / (‖Λ‖ + 1))] with r hr small
  have : ∀ ζ : Circle, (if hz : (r : ℂ) * ζ ∈ D then Pc hz else 0) = Pc (rcirc hr ζ) :=
    fun ζ => dite_eq_left (rcirc hr ζ)
  simp only [this]
  rw [fubini Λ h hr, dist_eq_norm, ← map_sub]
  have b : ‖sm h hr - h‖ ≤ ε / 2 / (‖Λ‖ + 1) :=
    (ContinuousMap.norm_le _ (by positivity)).mpr small
  calc ‖Λ (sm h hr - h)‖ ≤ ‖Λ‖ * (ε / 2 / (‖Λ‖ + 1)) := (Λ.le_opNorm _).trans (by gcongr)
    _ ≤ (‖Λ‖ + 1) * (ε / 2 / (‖Λ‖ + 1)) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The first claim of (d). -/
lemma weak (μ : ComplexMeasure Circle) (h : C) :
    Tendsto (fun r => ∫ ζ, h ζ * dil (PM μ) r ζ ∂m) (𝓝[<] 1) (𝓝 (cint μ h)) := by
  refine (sm_lim (byMeas μ) h).congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [dite_eq_left (rcirc hr ζ)]
  rfl

lemma of_closed (μ : ComplexMeasure Circle) {F : Set Circle} (hF : IsClosed F) :
    Tendsto (fun n => cint μ (fun ζ => ((hF.apprSeq n ζ : ℝ) : ℂ))) atTop (𝓝 (μ F)) := by
  let k : ℕ → C := fun n => ⟨fun ζ => ((hF.apprSeq n ζ : ℝ) : ℂ), by fun_prop⟩
  let i : Circle → ℂ := F.indicator fun _ => 1
  have ii : μ.Integrable i := (integrable_const (1 : ℂ)).indicator hF.measurableSet
  have eF : cint μ i = μ F := by
    simp [cint, i, VectorMeasure.integral_indicator_const (1 : ℂ) hF.measurableSet]
  have T : Tendsto (fun n => ∫ ζ, ‖k n ζ - i ζ‖ ∂μ.variation) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ.variation) (fun _ => (2 : ℝ))
      (F := fun n ζ => ‖k n ζ - i ζ‖) (f := fun _ => 0)
      (fun n => ((cint_int μ (k n)).sub ii).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ζ => ?_) (ae_of_all _ fun ζ => ?_)
    · simpa using this
    · rw [norm_norm]
      have a : ‖k n ζ‖ ≤ 1 := by
        simp only [k, ContinuousMap.coe_mk, norm_real, NNReal.norm_eq]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n ζ
      have b : ‖i ζ‖ ≤ 1 := by
        by_cases h : ζ ∈ F <;> simp [i, h]
      linarith [norm_sub_le (k n ζ) (i ζ)]
    · have h := (tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF)) ζ
      have h2 : Tendsto (fun n => k n ζ) atTop (𝓝 (i ζ)) := by
        have c : Continuous fun x : ℝ≥0 => ((x : ℝ) : ℂ) := by fun_prop
        have e : i ζ = (((F.indicator (fun _ => (1 : ℝ≥0)) ζ : ℝ≥0) : ℝ) : ℂ) := by
          by_cases h : ζ ∈ F <;> simp [i, h]
        rw [e]
        exact (c.tendsto _).comp h
      simpa using (h2.sub_const (i ζ)).norm
  rw [← eF, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) T
  have : cint μ (k n) - cint μ i = cint μ (fun ζ => k n ζ - i ζ) :=
    (VectorMeasure.integral_fun_sub (cint_int μ (k n)) ii).symm
  exact (congrArg norm this).trans_le (cint_le μ _)

/-- The integrals of the continuous functions determine a complex measure. -/
lemma determined {μ ν : ComplexMeasure Circle} (h : ∀ h : C, cint μ h = cint ν h) : μ = ν := by
  have closed : ∀ F : Set Circle, IsClosed F → μ F = ν F := fun F hF =>
    tendsto_nhds_unique (of_closed μ hF)
      ((of_closed ν hF).congr fun n => (h ⟨fun ζ => ((hF.apprSeq n ζ : ℝ) : ℂ), by fun_prop⟩).symm)
  exact VectorMeasure.ext_of_generateFrom {F | IsClosed F} closed
    (by rw [BorelSpace.measurable_eq (α := Circle), borel_eq_generateFrom_isClosed]) isPiSystem_isClosed
    (closed _ isClosed_univ)

/-- The second claim of (d). -/
lemma determined_coeff {μ ν : ComplexMeasure Circle}
    (h : ∀ n : ℤ, cint μ (fun ζ => (ζ : ℂ) ^ n) = cint ν (fun ζ => (ζ : ℂ) ^ n)) : μ = ν := by
  refine determined fun k => tendsto_nhds_unique (weak μ k) ((weak ν k).congr' ?_)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have e : PM ν (r * ζ) = PM μ (r * ζ) :=
    ((series_meas ν (rcirc hr ζ)).congr_fun fun n => by
      rw [show cint μ (mon (-n)) = cint ν (mon (-n)) from h (-n)]).unique (series_meas μ (rcirc hr ζ))
  simp only [dil, e]

/-- An integrable function with the coefficients `0` vanishes. -/
lemma zero_of_coeff {g : Circle → ℂ} (hg : Integrable g m) (h : ∀ n, coeff g n = 0) :
    ∀ᵐ ζ ∂m, g ζ = 0 := by
  filter_upwards [Radial.boundary hg] with ζ hζ
  refine tendsto_nhds_unique hζ (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have := series_fun hg (rcirc hr ζ)
  simp only [h, mul_zero] at this
  exact hasSum_zero.unique this

/-! ### Step 5 -/

/-- The theorem of Riesz and Fischer: square summable coefficients give a function in `L²`. -/
lemma fischer {b : ℤ → ℂ} (hb : Summable fun n => ‖b n‖ ^ 2) :
    ∃ g : Circle → ℂ, MemLp g 2 m ∧ ∀ n, coeff g n = b n := by
  have mem : Memℓp b 2 := memℓp_gen (by simpa using hb)
  let G := (AddCircle.fourierBasis (T := 2 * π)).repr.symm ⟨b, mem⟩
  have mp : MeasurePreserving e.symm m μ :=
    MeasurePreserving.symm e.toMeasurableEquiv mpCircle
  refine ⟨G ∘ e.symm, (Lp.memLp G).comp_measurePreserving mp, fun n => ?_⟩
  have : (G ∘ e.symm) ∘ e = G := by ext t; simp
  rw [coeff_eq, this, ← AddCircle.fourierBasis_repr]
  simp [G]

/-- For `f ∈ H²` the coefficients are square summable. -/
lemma square_sum {f : ℂ → ℂ} (hf : MemH 2 f) {a : ℕ → ℂ}
    (ha : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) : Summable fun n => ‖a n‖ ^ 2 := by
  have e2 : ENNReal.ofReal 2 = 2 := by simp
  have cf := hf.1.continuousOn
  have fin : hnorm 2 f ^ (2 : ℝ) ≠ ∞ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.2.ne).ne
  refine summable_of_sum_le (c := (hnorm 2 f ^ (2 : ℝ)).toReal) (fun _ => by positivity) fun s => ?_
  have lim : Tendsto (fun r : ℝ => ∑ n ∈ s, ‖a n‖ ^ 2 * r ^ (2 * n)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ s, ‖a n‖ ^ 2)) := by
    have : Continuous fun r : ℝ => ∑ n ∈ s, ‖a n‖ ^ 2 * r ^ (2 * n) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have S := square_mean ha hr.1 hr.2 (cont_dil cf hr)
  refine (sum_le_hasSum s (fun n _ => by have := hr.1; positivity) S).trans ?_
  have := Means.mean_le (p := 2) two_pos cf hr
  rw [e2] at this
  have := (ENNReal.ofReal_le_iff_le_toReal fin).mp this
  simpa [Means.mean] using this

/-- Part (e). -/
lemma square {f : ℂ → ℂ} (hf : MemH 2 f) {a : ℕ → ℂ}
    (ha : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) :
    ∃ g : Circle → ℂ, MemLp g 2 m ∧ (∀ z ∈ D, f z = PI g z) ∧ (∀ n : ℕ, coeff g n = a n) ∧
      (∀ n : ℤ, n < 0 → coeff g n = 0) ∧ IsBdry f g ∧
      Tendsto (fun r => eLpNorm (dil f r - g) 2 m) (𝓝[<] 1) (𝓝 0) ∧ eLpNorm g 2 m = hnorm 2 f := by
  have hs := square_sum hf ha
  obtain ⟨g, hg, cg⟩ := fischer (b := up a) (by
    refine ((up_sum fun n hn => by rw [up_neg _ hn]; simp).mp ?_).summable (a := ∑' n, ‖a n‖ ^ 2)
    simpa using hs.hasSum)
  have ig : Integrable g m := hg.integrable one_le_two
  have eq : ∀ z ∈ D, f z = PI g z := fun z hz => by
    have h := series_fun ig hz
    simp_rw [cg] at h
    rw [← up_sum fun n hn => by rw [up_neg _ hn, mul_zero]] at h
    exact ((ha z hz).congr_fun fun n => by rw [up_nat, kn_nat, mul_comm]).unique h
  have ed : ∀ r ∈ Ico (0 : ℝ) 1, dil f r = dil (PI g) r := fun r hr =>
    funext fun ζ => eq _ (rcirc hr ζ)
  have near : ∀ᶠ r in 𝓝[<] (1 : ℝ), dil (PI g) r = dil f r := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr using (ed r hr).symm
  have lim : Tendsto (fun r => eLpNorm (dil f r - g) 2 m) (𝓝[<] 1) (𝓝 0) :=
    (Lp_lim one_le_two (by simp) hg).congr' (near.mono fun r h => by rw [h])
  refine ⟨g, hg, eq, fun n => by rw [cg, up_nat], fun n hn => by rw [cg, up_neg _ hn], ?_, lim, ?_⟩
  · filter_upwards [Radial.boundary ig] with ζ hζ
    exact hζ.congr' (near.mono fun r h => by rw [h])
  · apply le_antisymm
    · refine ge_of_tendsto (by simpa using lim.add_const (hnorm 2 f)) ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      calc eLpNorm g 2 m = eLpNorm ((g - dil f r) + dil f r) 2 m := by rw [sub_add_cancel]
        _ ≤ eLpNorm (g - dil f r) 2 m + eLpNorm (dil f r) 2 m := eLpNorm_add_le one_le_two
        _ ≤ eLpNorm (dil f r - g) 2 m + hnorm 2 f := by
          rw [eLpNorm_sub_comm]
          gcongr
          exact le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) => eLpNorm (dil f r) 2 m) r hr
    · refine iSup₂_le fun r hr => ?_
      rw [ed r hr]
      exact contraction one_le_two hg hr

/-- ana.hardy.poisson.proof, parts (a) to (e). -/
theorem poisson :
    ((∀ z ∈ D, (∀ ζ, 0 < P z ζ ∧ P z ζ = (((ζ : ℂ) + z) / ((ζ : ℂ) - z)).re) ∧ ∫ ζ, P z ζ ∂m = 1) ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D → ∀ r ∈ Ico (0 : ℝ) 1, ∀ z ∈ D,
        f (r * z) = PI (dil f r) z ∧ (f (r * z)).re = PI (fun ζ => (dil f r ζ).re) z) ∧
    (∀ g : Circle → ℂ, Integrable g m → IsBdry (PI g) g) ∧
    (∀ (p : ℝ≥0∞) (g : Circle → ℂ), 1 ≤ p → MemLp g p m →
      (∀ r ∈ Ico (0 : ℝ) 1, eLpNorm (dil (PI g) r) p m ≤ eLpNorm g p m) ∧
      (p ≠ ∞ → Tendsto (fun r => eLpNorm (dil (PI g) r - g) p m) (𝓝[<] 1) (𝓝 0))) ∧
    ((∀ (μ : ComplexMeasure Circle) (h : Circle → ℂ), Continuous h →
        Tendsto (fun r => ∫ ζ, h ζ * dil (PM μ) r ζ ∂m) (𝓝[<] 1) (𝓝 (cint μ h))) ∧
      ∀ μ ν : ComplexMeasure Circle,
        (∀ n : ℤ, cint μ (fun ζ => (ζ : ℂ) ^ n) = cint ν (fun ζ => (ζ : ℂ) ^ n)) → μ = ν) ∧
    ∀ (f : ℂ → ℂ) (a : ℕ → ℂ), MemH 2 f → (∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) →
      ∃ g : Circle → ℂ, MemLp g 2 m ∧ (∀ z ∈ D, f z = PI g z) ∧ (∀ n : ℕ, coeff g n = a n) ∧
        (∀ n : ℤ, n < 0 → coeff g n = 0) ∧ IsBdry f g ∧
        Tendsto (fun r => eLpNorm (dil f r - g) 2 m) (𝓝[<] 1) (𝓝 0) ∧
        eLpNorm g 2 m = hnorm 2 f :=
  ⟨⟨fun _ hz => ⟨fun ζ => ⟨P_pos hz ζ, P_eq_re _ ζ⟩, total hz⟩,
      fun _ hf _ hr _ hz => ⟨reproduce hf hr hz, reproduce_re hf hr hz⟩⟩,
    fun _ hg => Radial.boundary hg,
    fun _ _ hp hg => ⟨fun _ hr => contraction hp hg hr, fun ht => Lp_lim hp ht hg⟩,
    ⟨fun μ h ch => weak μ ⟨h, ch⟩, fun _ _ h => determined_coeff h⟩,
    fun _ _ hf ha => square hf ha⟩

end
end Arche.Lessons.HardySpaces.Poisson
