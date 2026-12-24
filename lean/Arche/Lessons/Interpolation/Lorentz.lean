import Arche.Lessons.Interpolation.WeakInclusions
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Lorentz
open Defs WeakInclusions

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ}

/-! ### Step 1 -/

/-- Step 1: `∫ |f||g| = ∫_0^∞ ∫_{|f|>t} |g| dt ≤ |||g||| ∫_0^∞ d_f(t)^(1/p) dt`. -/
lemma pairing_le (hp : 0 < p) (hpq : 1 / p + 1 / q = 1) {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfin : lorentzSize p f μ ≠ ∞) :
    ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ testSize q g μ * lorentzSize p f μ := by
  -- a measurable representative of `f`
  obtain ⟨F, hF, hfF⟩ := hf
  rw [lorentzSize_congr hp hfF] at hfin ⊢
  have hconj : 1 - 1 / q = 1 / p := by linarith
  calc ∫⁻ x, ‖f x * g x‖ₑ ∂μ = ∫⁻ x, ‖g x‖ₑ * ‖F x‖ₑ ∂μ := by
        refine lintegral_congr_ae (hfF.mono fun x hx => ?_)
        simp only [hx, eNorm_mul]; rw [mul_comm]
    _ = ∫⁻ x, ‖F x‖ₑ ∂(μ.withDensity fun x => ‖g x‖ₑ) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hg.eNorm hF.eNorm.aemeasurable]; rfl
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.withDensity fun x => ‖g x‖ₑ) {x | t < ‖F x‖} := by
        have := setLIntegral_layers (μ := μ.withDensity fun x => ‖g x‖ₑ)
          hF.aestronglyMeasurable univ
        rwa [Measure.restrict_univ] at this
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | t < ‖F x‖}, ‖g x‖ₑ ∂μ :=
        lintegral_congr fun t => withDensity_apply _ (measurableSet_lt measurable_const hF.norm.measurable)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), testSize q g μ * distribution F μ t ^ (1 / p) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        rw [← hconj]
        exact setLIntegral_le_testSize (measurableSet_lt measurable_const hF.norm.measurable)
          (distribution_lt_top hp hfin ht)
    _ = _ := by rw [lintegral_const_mul _ (measurable_root p F μ)]; rfl

/-- The product of functions in the two spaces is integrable, with the bound for the integral. -/
lemma pairing (hp : 0 < p) (hpq : 1 / p + 1 / q = 1) {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfin : lorentzSize p f μ ≠ ∞) (hgfin : testSize q g μ ≠ ∞) :
    Integrable (fun x => f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤ (testSize q g μ).toReal * (lorentzSize p f μ).toReal := by
  have h := pairing_le hp hpq hf hg hfin
  have hlt := ENNReal.mul_lt_top hgfin.lt_top hfin.lt_top
  refine ⟨⟨hf.mul hg, h.trans_lt hlt⟩, ?_⟩
  rw [← ENNReal.toReal_mul]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hlt.ne ?_)
  simpa only [ofReal_norm] using h

/-! ### Step 2 -/

/-- A finitely additive set function that is at most `C ρ(E)^r`, for a finite measure `ρ` and
`r > 0`, is a measure with an integrable density. -/
lemma density_of_small (ρ : Measure X) [IsFiniteMeasure ρ] (φ : Set X → ℝ≥0∞) {C : ℝ≥0∞} {r : ℝ}
    (hC : C ≠ ∞) (hr : 0 < r)
    (hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → φ (A ∪ B) = φ A + φ B)
    (hb : ∀ A, MeasurableSet A → φ A ≤ C * ρ A ^ r) :
    ∃ h : X → ℝ, Measurable h ∧ Integrable h ρ ∧ (∀ x, 0 ≤ h x) ∧
      ∀ A, MeasurableSet A → (φ A).toReal = ∫ x in A, h x ∂ρ := by
  have h0 : φ ∅ = 0 := le_antisymm
    ((hb ∅ .empty).trans (by simp [ENNReal.zero_rpow_of_pos hr])) zero_le
  have hU : ∀ ⦃A : ℕ → Set X⦄ (_ : ∀ i, MeasurableSet (A i)), Pairwise (Function.onFun Disjoint A) →
      φ (⋃ i, A i) = ∑' i, φ (A i) := by
    intro A hA hd
    have hpart : ∀ n, MeasurableSet (⋃ i ∈ Finset.range n, A i) := fun n =>
      Finset.measurableSet_biUnion _ fun i _ => hA i
    have hfs : ∀ n, φ (⋃ i ∈ Finset.range n, A i) = ∑ i ∈ Finset.range n, φ (A i) := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, ← hadd _ _ (hpart n) (hA n)]
        · congr 1; ext x
          simp only [mem_iUnion, Finset.mem_range, mem_union, exists_prop, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨i, h | rfl, hx⟩
            · exact Or.inl ⟨i, h, hx⟩
            · exact Or.inr hx
          · rintro (⟨i, h, hx⟩ | hx)
            · exact ⟨i, Or.inl h, hx⟩
            · exact ⟨n, Or.inr rfl, hx⟩
        · rw [Set.disjoint_iUnion₂_left]
          intro i hi
          exact hd (Finset.mem_range.mp hi).ne
    -- the measure of the rest tends to `0`, and so does its value
    have hrest : Tendsto (fun n => ρ ((⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := ρ)
        (s := fun n => (⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i)
        (fun n => ((MeasurableSet.iUnion hA).diff (hpart n)).nullMeasurableSet)
        (fun m n hmn => sdiff_subset_sdiff_right
          (biUnion_subset_biUnion_left fun i hi =>
            Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hmn)))
        ⟨0, measure_ne_top _ _⟩
      have he : (⋂ n, (⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_empty_iff_false,
          iff_false, not_forall]
        by_cases hx : ∃ i, x ∈ A i
        · obtain ⟨i, hi⟩ := hx
          exact ⟨i + 1, fun h => h.2 ⟨i, by simp, hi⟩⟩
        · exact ⟨0, fun h => hx h.1⟩
      rwa [he, measure_empty] at h
    have hrest' : Tendsto (fun n => φ ((⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => C * ρ ((⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i) ^ r) atTop
          (𝓝 (C * 0 ^ r)) :=
        ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp hrest)
          (Or.inr hC)
      rw [ENNReal.zero_rpow_of_pos hr, mul_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun n => hb _ ((MeasurableSet.iUnion hA).diff (hpart n))
    have hsum : ∀ n, φ (⋃ i, A i) = ∑ i ∈ Finset.range n, φ (A i) +
        φ ((⋃ i, A i) \ ⋃ i ∈ Finset.range n, A i) := by
      intro n
      rw [← hfs, ← hadd _ _ (hpart n) ((MeasurableSet.iUnion hA).diff (hpart n))
        disjoint_sdiff_right, union_sdiff_cancel]
      exact iUnion₂_subset fun i _ => subset_iUnion A i
    have hlim := (ENNReal.tendsto_nat_tsum fun i => φ (A i)).add hrest'
    rw [add_zero] at hlim
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hsum) hlim
  let κ : Measure X := Measure.ofMeasurable (fun A _ => φ A) h0 hU
  have hκ : ∀ A, MeasurableSet A → κ A = φ A := fun A hA => Measure.ofMeasurable_apply A hA
  have : IsFiniteMeasure κ := ⟨by
    rw [hκ _ .univ]
    exact (hb _ .univ).trans_lt (ENNReal.mul_lt_top hC.lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr.le (measure_ne_top _ _)))⟩
  have hac : κ ≪ ρ := Measure.AbsolutelyContinuous.mk fun A hA hz => by
    rw [hκ A hA]
    exact le_antisymm ((hb A hA).trans (by simp [hz, ENNReal.zero_rpow_of_pos hr])) zero_le
  -- Radon-Nikodym
  refine ⟨fun x => (κ.rnDeriv ρ x).toReal, (Measure.measurable_rnDeriv κ ρ).ennreal_toReal,
    Measure.integrable_toReal_rnDeriv, fun _ => ENNReal.toReal_nonneg, fun A hA => ?_⟩
  rw [← hκ A hA, Measure.setIntegral_toReal_rnDeriv hac A]; rfl

/-- Step 2 for a real additive function `ν` with `|ν(E)| ≤ C ρ(E)^r`: with
`ν⁺(E) = sup {ν(F) : F ⊆ E}` both `ν⁺` and `ν⁺ - ν` have densities. -/
lemma real_density (ρ : Measure X) [IsFiniteMeasure ρ] (ν : Set X → ℝ) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → ν (A ∪ B) = ν A + ν B)
    (hb : ∀ A, MeasurableSet A → |ν A| ≤ C * (ρ A).toReal ^ r) :
    ∃ h : X → ℝ, Measurable h ∧ Integrable h ρ ∧
      ∀ A, MeasurableSet A → ν A = ∫ x in A, h x ∂ρ := by
  have h0 : ν ∅ = 0 := by
    have := hb ∅ .empty
    simp [Real.zero_rpow hr.ne'] at this
    exact this
  have hCr : ∀ A, ENNReal.ofReal (C * (ρ A).toReal ^ r) = ENNReal.ofReal C * ρ A ^ r := fun A => by
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let φ : Set X → ℝ≥0∞ := fun A => ⨆ (F : Set X) (_ : MeasurableSet F ∧ F ⊆ A), ENNReal.ofReal (ν F)
  have hle : ∀ {A F}, MeasurableSet F → F ⊆ A → ENNReal.ofReal (ν F) ≤ φ A := fun hF h =>
    le_iSup₂_of_le _ ⟨hF, h⟩ le_rfl
  have hφb : ∀ A, MeasurableSet A → φ A ≤ ENNReal.ofReal C * ρ A ^ r := by
    intro A _
    refine iSup₂_le fun F hF => ?_
    rw [← hCr]
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hb F hF.1).trans ?_))
    have := ENNReal.toReal_mono (measure_ne_top ρ A) (measure_mono hF.2)
    gcongr
  have hφt : ∀ A, MeasurableSet A → φ A ≠ ∞ := fun A hA => ((hφb A hA).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hr.le (measure_ne_top _ _)))).ne
  -- subsets of the two pieces can be chosen independently
  have hφadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      φ (A ∪ B) = φ A + φ B := by
    intro A B hA hB hd
    refine le_antisymm (iSup₂_le fun F hF => ?_) ?_
    · have hs : F = (F ∩ A) ∪ (F ∩ B) := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hF.2]
      rw [hs, hadd _ _ (hF.1.inter hA) (hF.1.inter hB)
        (hd.mono inter_subset_right inter_subset_right)]
      exact ENNReal.ofReal_add_le.trans (add_le_add (hle (hF.1.inter hA) inter_subset_right)
        (hle (hF.1.inter hB) inter_subset_right))
    · refine ENNReal.biSup_add_biSup_le' (p := fun F => MeasurableSet F ∧ F ⊆ A)
        (q := fun F => MeasurableSet F ∧ F ⊆ B) ⟨∅, .empty, empty_subset _⟩
        ⟨∅, .empty, empty_subset _⟩ fun F hF G hG => ?_
      -- replace a set with a negative value by the empty set
      have pos : ∀ F, MeasurableSet F → ∃ F', MeasurableSet F' ∧ F' ⊆ F ∧ 0 ≤ ν F' ∧
          ENNReal.ofReal (ν F) = ENNReal.ofReal (ν F') := by
        intro F hF
        rcases le_total 0 (ν F) with h | h
        · exact ⟨F, hF, Subset.rfl, h, rfl⟩
        · exact ⟨∅, .empty, empty_subset _, h0.ge, by rw [h0, ENNReal.ofReal_of_nonpos h]; simp⟩
      obtain ⟨F', hF', hs, hn, he⟩ := pos F hF.1
      obtain ⟨G', hG', hs', hn', he'⟩ := pos G hG.1
      rw [he, he', ← ENNReal.ofReal_add hn hn', ← hadd F' G' hF' hG'
        (hd.mono (hs.trans hF.2) (hs'.trans hG.2))]
      exact hle (hF'.union hG') (union_subset_union (hs.trans hF.2) (hs'.trans hG.2))
  have hφν : ∀ A, MeasurableSet A → 0 ≤ (φ A).toReal - ν A := fun A hA => by
    have := (ENNReal.ofReal_le_iff_le_toReal (hφt A hA)).mp (hle hA Subset.rfl)
    linarith
  obtain ⟨h₁, hm₁, hi₁, -, he₁⟩ := density_of_small ρ φ ENNReal.ofReal_ne_top hr hφadd hφb
  obtain ⟨h₂, hm₂, hi₂, -, he₂⟩ := density_of_small ρ
    (fun A => ENNReal.ofReal ((φ A).toReal - ν A))
    (C := ENNReal.ofReal (2 * C)) ENNReal.ofReal_ne_top hr
    (fun A B hA hB hd => by
      rw [← ENNReal.ofReal_add (hφν A hA) (hφν B hB), hφadd A B hA hB hd, hadd A B hA hB hd,
        ENNReal.toReal_add (hφt A hA) (hφt B hB)]
      congr 1; ring)
    (fun A hA => by
      have h1 : (φ A).toReal ≤ C * (ρ A).toReal ^ r := by
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        rw [hCr]; exact hφb A hA
      have h2 := (abs_le.mp (hb A hA)).1
      calc _ ≤ ENNReal.ofReal (2 * (C * (ρ A).toReal ^ r)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = _ := by rw [ENNReal.ofReal_mul two_pos.le, hCr, ENNReal.ofReal_mul two_pos.le, mul_assoc])
  refine ⟨fun x => h₁ x - h₂ x, hm₁.sub hm₂, hi₁.sub hi₂, fun A hA => ?_⟩
  rw [integral_sub hi₁.integrableOn hi₂.integrableOn, ← he₁ A hA, ← he₂ A hA]
  rw [ENNReal.toReal_ofReal (hφν A hA)]; ring

/-! ### The space and the functional -/

/-- The space `L^{p,1}(μ)`, as a space of functions. -/
def lorentzSpace (hp : 1 ≤ p) (μ : Measure X) : Submodule ℂ (X → ℂ) where
  carrier := {f | AEStronglyMeasurable f μ ∧ lorentzSize p f μ ≠ ∞}
  add_mem' := fun ⟨hf, hf'⟩ ⟨hg, hg'⟩ => ⟨hf.add hg, ((lorentzSize_add hp).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hf'.lt_top,
      ENNReal.mul_lt_top (by simp) hg'.lt_top⟩)).ne⟩
  zero_mem' := ⟨aestronglyMeasurable_zero, by rw [lorentzSize_zero (by linarith)]; simp⟩
  smul_mem' := fun c f ⟨hf, hf'⟩ => ⟨hf.const_smul c, by
    rw [lorentzSize_smul (by linarith)]
    exact (ENNReal.mul_lt_top (by simp) hf'.lt_top).ne⟩

/-- A function that is bounded by `c` on a set of finite measure and `0` outside. -/
lemma mem_of_bound (hp : 1 ≤ p) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {A : Set X}
    (hA : μ A ≠ ∞) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ A.indicator (fun _ => c) x) :
    f ∈ lorentzSpace hp μ ∧ (lorentzSize p f μ).toReal ≤ c * (μ A).toReal ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 := lorentzSize_le_of_bound (μ := μ) hp0 h
  have h2 : ENNReal.ofReal c * μ A ^ (1 / p) ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA)).ne
  refine ⟨⟨hf, (h1.trans_lt h2.lt_top).ne⟩, (ENNReal.toReal_mono h2 h1).trans ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_rpow]

/-- The indicator function with complex values. -/
def ind (A : Set X) : X → ℂ := A.indicator fun _ => 1

omit [MeasurableSpace X] in
lemma ind_bound (A : Set X) (x : X) : ‖ind A x‖ ≤ A.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ A <;> simp [ind, h]

lemma ind_meas {A : Set X} (hA : MeasurableSet A) : AEStronglyMeasurable (ind A) μ :=
  (stronglyMeasurable_const.indicator hA).aestronglyMeasurable

section Functional
variable {hp : 1 ≤ p} (Λ : lorentzSpace hp μ →ₗ[ℂ] ℂ)

/-- `Λ` on all functions, with the value `0` outside of the space. -/
def ext (f : X → ℂ) : ℂ := by
  classical exact if h : f ∈ lorentzSpace hp μ then Λ ⟨f, h⟩ else 0

variable {Λ}
lemma ext_of {f : X → ℂ} (h : f ∈ lorentzSpace hp μ) : ext Λ f = Λ ⟨f, h⟩ := by
  simp [ext, h]

lemma ext_add {f g : X → ℂ} (hf : f ∈ lorentzSpace hp μ) (hg : g ∈ lorentzSpace hp μ) :
    ext Λ (f + g) = ext Λ f + ext Λ g := by
  rw [ext_of hf, ext_of hg, ext_of (add_mem hf hg), ← map_add]; rfl

lemma ext_sub {f g : X → ℂ} (hf : f ∈ lorentzSpace hp μ) (hg : g ∈ lorentzSpace hp μ) :
    ext Λ (f - g) = ext Λ f - ext Λ g := by
  rw [ext_of hf, ext_of hg, ext_of (sub_mem hf hg), ← map_sub]; rfl

lemma ext_smul {f : X → ℂ} (c : ℂ) (hf : f ∈ lorentzSpace hp μ) :
    ext Λ (c • f) = c * ext Λ f := by
  rw [ext_of hf, ext_of (Submodule.smul_mem _ c hf), ← smul_eq_mul, ← map_smul]; rfl

variable {K : ℝ}

lemma ext_bound (hK : 0 ≤ K) (hΛ : ∀ f : lorentzSpace hp μ, ‖Λ f‖ ≤ K * (lorentzSize p (f : X → ℂ) μ).toReal)
    (f : X → ℂ) : ‖ext Λ f‖ ≤ K * (lorentzSize p f μ).toReal := by
  by_cases h : f ∈ lorentzSpace hp μ
  · rw [ext_of h]; exact hΛ ⟨f, h⟩
  · simp only [ext, h, dite_false, norm_zero]; positivity

/-- Step 2 on one set `Y` of finite measure. -/
lemma density_on (hK : 0 ≤ K)
    (hΛ : ∀ f : lorentzSpace hp μ, ‖Λ f‖ ≤ K * (lorentzSize p (f : X → ℂ) μ).toReal)
    {Y : Set X} (hY : MeasurableSet Y) (hYf : μ Y ≠ ∞) :
    ∃ G : X → ℂ, Measurable G ∧ IntegrableOn G Y μ ∧
      ∀ A, MeasurableSet A → A ⊆ Y → ext Λ (ind A) = ∫ x in A, G x ∂μ := by
  have hp0 : 0 < p := by linarith
  have : IsFiniteMeasure (μ.restrict Y) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hYf.lt_top⟩
  have hfin : ∀ A, μ (A ∩ Y) ≠ ∞ := fun A => (measure_mono inter_subset_right |>.trans_lt
    hYf.lt_top).ne
  have hmem : ∀ A, MeasurableSet A → ind (A ∩ Y) ∈ lorentzSpace hp μ ∧
      (lorentzSize p (ind (A ∩ Y)) μ).toReal ≤ 1 * (μ (A ∩ Y)).toReal ^ (1 / p) := fun A hA =>
    mem_of_bound hp (ind_meas (hA.inter hY)) (hfin A) zero_le_one (ind_bound _)
  have hadd : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ext Λ (ind ((A ∪ B) ∩ Y)) = ext Λ (ind (A ∩ Y)) + ext Λ (ind (B ∩ Y)) := by
    intro A B hA hB hd
    rw [← ext_add (hmem A hA).1 (hmem B hB).1]
    congr 1
    unfold ind
    rw [union_inter_distrib_right, indicator_union_of_disjoint
      (hd.mono inter_subset_left inter_subset_left)]
    rfl
  have hb : ∀ A, MeasurableSet A →
      ‖ext Λ (ind (A ∩ Y))‖ ≤ K * ((μ.restrict Y) A).toReal ^ (1 / p) := by
    intro A hA
    rw [Measure.restrict_apply hA]
    refine (ext_bound hK hΛ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa using (hmem A hA).2
  obtain ⟨h₁, hm₁, hi₁, he₁⟩ := real_density (μ.restrict Y) (fun A => (ext Λ (ind (A ∩ Y))).re)
    hK (show 0 < 1 / p by positivity) (fun A B hA hB hd => by simp only [hadd A B hA hB hd, Complex.add_re])
    fun A hA => (Complex.abs_re_le_norm _).trans (hb A hA)
  obtain ⟨h₂, hm₂, hi₂, he₂⟩ := real_density (μ.restrict Y) (fun A => (ext Λ (ind (A ∩ Y))).im)
    hK (show 0 < 1 / p by positivity) (fun A B hA hB hd => by simp only [hadd A B hA hB hd, Complex.add_im])
    fun A hA => (Complex.abs_im_le_norm _).trans (hb A hA)
  have hGm : Measurable fun x => (h₁ x : ℂ) + (h₂ x : ℂ) * Complex.I :=
    (Complex.measurable_ofReal.comp hm₁).add ((Complex.measurable_ofReal.comp hm₂).mul_const _)
  have hGi : Integrable (fun x => (h₁ x : ℂ) + (h₂ x : ℂ) * Complex.I) (μ.restrict Y) :=
    hi₁.ofReal.add (hi₂.ofReal.mul_const _)
  refine ⟨_, hGm, hGi, fun A hA hAY => ?_⟩
  have hr : (μ.restrict Y).restrict A = μ.restrict A := by
    rw [Measure.restrict_restrict hA, inter_eq_left.mpr hAY]
  have e₁ : (ext Λ (ind A)).re = ∫ x in A, h₁ x ∂μ := by
    have := he₁ A hA
    rwa [inter_eq_left.mpr hAY, hr] at this
  have e₂ : (ext Λ (ind A)).im = ∫ x in A, h₂ x ∂μ := by
    have := he₂ A hA
    rwa [inter_eq_left.mpr hAY, hr] at this
  have hi₁' : Integrable (fun x => (h₁ x : ℂ)) (μ.restrict A) := by
    rw [← hr]; exact hi₁.ofReal.integrableOn
  have hi₂' : Integrable (fun x => (h₂ x : ℂ) * Complex.I) (μ.restrict A) := by
    rw [← hr]; exact (hi₂.ofReal.mul_const _).integrableOn
  have e₃ : ∫ x in A, ((h₁ x : ℂ) + (h₂ x : ℂ) * Complex.I) ∂μ =
      ((∫ x in A, h₁ x ∂μ : ℝ) : ℂ) + ((∫ x in A, h₂ x ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [integral_add hi₁' hi₂', integral_mul_const]
    congr 1
    · exact integral_ofReal
    · congr 1; exact integral_ofReal
  rw [e₃, ← e₁, ← e₂]
  exact (Complex.re_add_im _).symm

/-- Step 2: one density on the whole space. -/
lemma density [SigmaFinite μ] (hK : 0 ≤ K)
    (hΛ : ∀ f : lorentzSpace hp μ, ‖Λ f‖ ≤ K * (lorentzSize p (f : X → ℂ) μ).toReal) :
    ∃ g : X → ℂ, Measurable g ∧ ∀ n, IntegrableOn g (spanningSets μ n) μ ∧
      ∀ A, MeasurableSet A → A ⊆ spanningSets μ n → ext Λ (ind A) = ∫ x in A, g x ∂μ := by
  choose G hGm hGi hG using fun n => density_on hK hΛ (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne
  -- the densities agree on the smaller set
  have hagree : ∀ m n, m ≤ n → ∀ᵐ x ∂μ, x ∈ spanningSets μ m → G m x = G n x := by
    intro m n hmn
    rw [← ae_restrict_iff' (measurableSet_spanningSets μ m)]
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hGi m)
      ((hGi n).mono_set (monotone_spanningSets μ hmn)) fun A hA _ => ?_
    rw [Measure.restrict_restrict hA, ← hG m _ (hA.inter (measurableSet_spanningSets μ m))
      inter_subset_right, ← hG n _ (hA.inter (measurableSet_spanningSets μ m))
      (inter_subset_right.trans (monotone_spanningSets μ hmn))]
  let g : X → ℂ := fun x => G (spanningSetsIndex μ x) x
  have hgm : Measurable g :=
    (measurable_from_prod_countable_left (f := fun z : X × ℕ => G z.2 z.1) hGm).comp
      (measurable_id.prodMk (measurableSet_spanningSetsIndex μ))
  have hgG : ∀ n, ∀ᵐ x ∂μ, x ∈ spanningSets μ n → g x = G n x := by
    intro n
    have hall : ∀ᵐ x ∂μ, ∀ m, m ≤ n → x ∈ spanningSets μ m → G m x = G n x :=
      ae_all_iff.mpr fun m => by
        by_cases h : m ≤ n
        · exact (hagree m n h).mono fun x hx _ => hx
        · exact ae_of_all _ fun x h' => absurd h' h
    refine hall.mono fun x hx hxn => hx _ ?_ (mem_spanningSetsIndex μ x)
    by_contra hlt
    have h1 := (spanningSetsIndex_eq_iff μ).mp (rfl : spanningSetsIndex μ x = _)
    rw [disjointed_eq_inter_compl] at h1
    exact (mem_iInter₂.mp h1.2 n (not_le.mp hlt)) hxn
  refine ⟨g, hgm, fun n => ⟨?_, fun A hA hAn => ?_⟩⟩
  · exact (hGi n).congr (((ae_restrict_iff' (measurableSet_spanningSets μ n)).mpr
      ((hgG n).mono fun x hx h => (hx h).symm)))
  · rw [hG n A hA hAn]
    exact setIntegral_congr_ae hA ((hgG n).mono fun x hx h => (hx (hAn h)).symm)

/-! ### Step 3 -/

/-- Step 3 for functions with finitely many values, by linearity. -/
lemma on_simple {g : X → ℂ} {Y : Set X} (hY : MeasurableSet Y) (hYf : μ Y ≠ ∞)
    (hgi : IntegrableOn g Y μ)
    (hg : ∀ A, MeasurableSet A → A ⊆ Y → ext Λ (ind A) = ∫ x in A, g x ∂μ)
    (h : SimpleFunc X ℂ) :
    Y.indicator h ∈ lorentzSpace hp μ ∧ IntegrableOn (fun x => h x * g x) Y μ ∧
      ext Λ (Y.indicator h) = ∫ x in Y, h x * g x ∂μ := by
  induction h using SimpleFunc.induction with
  | const c hs =>
    rename_i s
    have e1 : Y.indicator (SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
        c • ind (s ∩ Y) := by
      ext x
      by_cases h1 : x ∈ Y <;> by_cases h2 : x ∈ s <;> simp [ind, h1, h2]
    have e2 : (fun x => (SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) x
        * g x) = s.indicator fun x => c * g x := by
      ext x
      by_cases h2 : x ∈ s <;> simp [h2]
    have hm : ind (s ∩ Y) ∈ lorentzSpace hp μ := (mem_of_bound hp (ind_meas (hs.inter hY))
      ((measure_mono inter_subset_right).trans_lt hYf.lt_top).ne zero_le_one (ind_bound _)).1
    rw [e1, e2]
    refine ⟨Submodule.smul_mem _ c hm, (hgi.const_mul c).indicator hs, ?_⟩
    rw [ext_smul c hm, hg _ (hs.inter hY) inter_subset_right, integral_indicator hs,
      Measure.restrict_restrict hs, integral_const_mul]
  | add _ h1 h2 =>
    rename_i a b _
    have e1 : Y.indicator (a + b : SimpleFunc X ℂ) = Y.indicator a + Y.indicator b :=
      indicator_add _ _ _
    have e2 : (fun x => (a + b : SimpleFunc X ℂ) x * g x) = fun x => a x * g x + b x * g x := by
      ext x; simp [add_mul]
    rw [e1, e2]
    refine ⟨add_mem h1.1 h2.1, h1.2.1.add h2.2.1, ?_⟩
    rw [ext_add h1.1 h2.1, h1.2.2, h2.2.2, integral_add h1.2.1 h2.2.1]

/-- Step 3: `Λ f = ∫ f g` for bounded `f` that is `0` outside `Y`. -/
lemma on_bounded (hK : 0 ≤ K)
    (hΛ : ∀ f : lorentzSpace hp μ, ‖Λ f‖ ≤ K * (lorentzSize p (f : X → ℂ) μ).toReal)
    {g : X → ℂ} {Y : Set X} (hY : MeasurableSet Y) (hYf : μ Y ≠ ∞) (hgi : IntegrableOn g Y μ)
    (hg : ∀ A, MeasurableSet A → A ⊆ Y → ext Λ (ind A) = ∫ x in A, g x ∂μ)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (h0 : ∀ x ∉ Y, f x = 0) :
    ext Λ f = ∫ x, f x * g x ∂μ := by
  have hYi : ∫ x, f x * g x ∂μ = ∫ x in Y, f x * g x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h0 x hx, zero_mul]).symm
  have hfg : IntegrableOn (fun x => f x * g x) Y μ :=
    hgi.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hC)
  have hfm : f ∈ lorentzSpace hp μ := by
    refine (mem_of_bound hp hf.aestronglyMeasurable hYf (c := |C|) (abs_nonneg _) fun x => ?_).1
    by_cases h : x ∈ Y
    · rw [indicator_of_mem h]; exact (hC x).trans (le_abs_self _)
    · rw [indicator_of_notMem h, h0 x h, norm_zero]
  set B : ℝ := K * (μ Y).toReal ^ (1 / p) + ∫ x in Y, ‖g x‖ ∂μ with hB
  have hB0 : 0 ≤ B := by positivity
  rw [hYi, ← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, hh, -⟩ := exists_simple_approx hf hC (ε := ε / (B + 1)) (by positivity)
  set δ := ε / (B + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨h1, h2, h3⟩ := on_simple (hp := hp) (Λ := Λ) hY hYf hgi hg h
  have hd : ∀ x, ‖(f - Y.indicator h) x‖ ≤ Y.indicator (fun _ => δ) x := by
    intro x
    by_cases hx : x ∈ Y
    · rw [Pi.sub_apply, indicator_of_mem hx, indicator_of_mem hx]; exact hh x
    · rw [Pi.sub_apply, indicator_of_notMem hx, indicator_of_notMem hx, h0 x hx]; simp
  have b1 : ‖ext Λ f - ext Λ (Y.indicator h)‖ ≤ K * (δ * (μ Y).toReal ^ (1 / p)) := by
    rw [← ext_sub hfm h1]
    exact (ext_bound hK hΛ _).trans (mul_le_mul_of_nonneg_left
      (mem_of_bound hp (hfm.1.sub h1.1) hYf hδ0.le hd).2 hK)
  have b2 : ‖∫ x in Y, h x * g x ∂μ - ∫ x in Y, f x * g x ∂μ‖ ≤ δ * ∫ x in Y, ‖g x‖ ∂μ := by
    rw [← integral_sub h2 hfg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hgi.norm.const_mul δ) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hh x) (norm_nonneg _)
  calc ‖ext Λ f - ∫ x in Y, f x * g x ∂μ‖
      = ‖(ext Λ f - ext Λ (Y.indicator h)) +
          (∫ x in Y, h x * g x ∂μ - ∫ x in Y, f x * g x ∂μ)‖ := by rw [h3]; congr 1; ring
    _ ≤ K * (δ * (μ Y).toReal ^ (1 / p)) + δ * ∫ x in Y, ‖g x‖ ∂μ :=
        (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = ε * (B / (B + 1)) := by rw [hδ, hB]; field_simp
    _ ≤ ε * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = 0 + ε := by ring

end Functional

/-! ### Step 4 -/

/-- Step 4: if `|∫ f g| ≤ K ‖f‖_{p,1}` for the measurable `f` with `|f| ≤ 1` that are `0` outside
some `X_n`, then `|||g|||_{p',∞} ≤ K`. It is tested with `f = conj g / |g|`. -/
lemma test_le [SigmaFinite μ] (hp : 1 ≤ p) (hpq : 1 / p + 1 / q = 1) {K : ℝ} (hK : 0 ≤ K)
    {g : X → ℂ} (hg : AEStronglyMeasurable g μ) (hgi : ∀ n, IntegrableOn g (spanningSets μ n) μ)
    (h : ∀ n, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) → (∀ x ∉ spanningSets μ n, f x = 0) →
      ‖∫ x, f x * g x ∂μ‖ ≤ K * (lorentzSize p f μ).toReal) :
    testSize q g μ ≤ ENNReal.ofReal K := by
  have hp0 : 0 < p := by linarith
  have hconj : 1 - 1 / q = 1 / p := by linarith
  obtain ⟨G, hG, hgG⟩ := hg
  have hGi : ∀ n, IntegrableOn G (spanningSets μ n) μ := fun n =>
    (hgi n).congr (ae_restrict_of_ae hgG)
  have hG' := hG.measurable
  rw [testSize_congr hgG]
  refine testSize_le fun A hA hA0 hAf => ?_
  rw [hconj]
  let F : ℕ → X → ℂ := fun n =>
    (A ∩ spanningSets μ n).indicator fun x => (starRingEnd ℂ) (G x) / (‖G x‖ : ℂ)
  have hS : ∀ n, MeasurableSet (A ∩ spanningSets μ n) := fun n =>
    hA.inter (measurableSet_spanningSets μ n)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((Complex.continuous_conj.measurable.comp hG').div
      (Complex.measurable_ofReal.comp hG'.norm)).indicator (hS n)
  have hF1 : ∀ n x, ‖F n x‖ ≤ A.indicator (fun _ => (1 : ℝ)) x := by
    intro n x
    by_cases hx : x ∈ A ∩ spanningSets μ n
    · simp only [F, indicator_of_mem hx, indicator_of_mem hx.1, norm_div, RCLike.norm_conj,
        Complex.norm_real, norm_norm]
      exact div_self_le_one _
    · simp only [F, indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hFG : ∀ n x, F n x * G x = (A ∩ spanningSets μ n).indicator (fun x => (‖G x‖ : ℂ)) x := by
    intro n x
    by_cases hx : x ∈ A ∩ spanningSets μ n
    · simp only [F, indicator_of_mem hx]
      rcases eq_or_ne (G x) 0 with h0 | h0
      · simp [h0]
      · have : (‖G x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp
    · simp only [F, indicator_of_notMem hx, zero_mul]
  -- the bound on `A ∩ X_n`
  have hn : ∀ n, ∫⁻ x in A ∩ spanningSets μ n, ‖G x‖ₑ ∂μ ≤ ENNReal.ofReal K * μ A ^ (1 / p) := by
    intro n
    have h1 := h n (F n) (hFm n)
      (fun x => (hF1 n x).trans (indicator_le_self' (fun _ _ => zero_le_one) x))
      fun x hx => indicator_of_notMem (fun hx' : x ∈ A ∩ spanningSets μ n => hx hx'.2) _
    have h2 : ∫ x, F n x * g x ∂μ = ((∫ x in A ∩ spanningSets μ n, ‖G x‖ ∂μ : ℝ) : ℂ) := by
      rw [integral_congr_ae (g := fun x => F n x * G x) (hgG.mono fun x hx => by simp only [hx])]
      simp only [hFG]
      rw [integral_indicator (hS n)]; exact integral_ofReal
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    have h3 := (mem_of_bound hp (hFm n).aestronglyMeasurable hAf.ne zero_le_one (hF1 n)).2
    have h4 : ∫ x in A ∩ spanningSets μ n, ‖G x‖ ∂μ ≤ K * (μ A).toReal ^ (1 / p) :=
      h1.trans (mul_le_mul_of_nonneg_left (by simpa using h3) hK)
    have h5 := ENNReal.ofReal_le_ofReal h4
    rw [ofReal_integral_norm_eq_lintegral_eNorm ((hGi n).mono_set inter_subset_right),
      ENNReal.ofReal_mul hK, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hAf.ne] at h5
    exact h5
  have hU : A = ⋃ n, A ∩ spanningSets μ n := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  conv_lhs => rw [hU]
  rw [setLIntegral_iUnion_of_directed]
  · exact iSup_le hn
  · exact Monotone.directed_le fun m n hmn =>
      inter_subset_inter_right _ (monotone_spanningSets μ hmn)

/-! ### Step 5 -/

/-- The truncations of `f` converge to `f` in `L^{p,1}`. -/
lemma truncation [SigmaFinite μ] (hp : 0 < p) {f : X → ℂ} (hf : Measurable f)
    (hfin : lorentzSize p f μ ≠ ∞) :
    Tendsto (fun n : ℕ => lorentzSize p
      (f - (spanningSets μ n ∩ {x | ‖f x‖ ≤ n}).indicator f) μ) atTop (𝓝 0) := by
  set D : ℕ → Set X := fun n => spanningSets μ n ∩ {x | ‖f x‖ ≤ n} with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (measurableSet_spanningSets μ n).inter (measurableSet_le hf.norm measurable_const)
  have hmono : Monotone D := fun m n hmn => inter_subset_inter (monotone_spanningSets μ hmn)
    fun x (hx : ‖f x‖ ≤ m) => show ‖f x‖ ≤ n from hx.trans (by exact_mod_cast hmn)
  have hset : ∀ t : ℝ, 0 < t → ∀ n, {x | t < ‖(f - (D n).indicator f) x‖} =
      {x | t < ‖f x‖} \ D n := by
    intro t ht n
    ext x
    by_cases hx : x ∈ D n
    · simp [hx, ht.le]
    · simp [hx]
  have hzero : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => distribution (f - (D n).indicator f) μ t) atTop (𝓝 0) := by
    intro t ht
    simp only [distribution, hset t ht]
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => {x | t < ‖f x‖} \ D n)
      (fun n => ((measurableSet_lt measurable_const hf.norm).diff (hDm n)).nullMeasurableSet)
      (fun m n hmn => sdiff_subset_sdiff_right (hmono hmn))
      ⟨0, ((measure_mono sdiff_subset).trans_lt (distribution_lt_top hp hfin ht)).ne⟩
    have he : (⋂ n, {x | t < ‖f x‖} \ D n) = ∅ := by
      ext x
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_ge ‖f x‖
      refine ⟨max n (spanningSetsIndex μ x), fun hx => hx.2 ⟨?_, ?_⟩⟩
      · exact mem_spanningSets_of_index_le μ x (le_max_right _ _)
      · exact hn.trans (by exact_mod_cast le_max_left _ _)
    rwa [he, measure_empty] at h
  have hle : ∀ n x, ‖(f - (D n).indicator f) x‖ ≤ ‖f x‖ := by
    intro n x
    by_cases hx : x ∈ D n <;> simp [hx]
  have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun n t => distribution (f - (D n).indicator f) μ t ^ (1 / p)) (f := fun _ => 0)
    (fun t => distribution f μ t ^ (1 / p)) (fun n => measurable_root p _ μ)
    (fun n => ae_of_all _ fun t => ENNReal.rpow_le_rpow
      (distribution_mono (ae_of_all _ (hle n)) t) (by positivity)) hfin
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have h := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto _ |>.comp (hzero t ht)
      rwa [ENNReal.zero_rpow_of_pos (by positivity)] at h)
  rwa [lintegral_zero] at this

/-- **ana.interpolation.lorentz.proof** -/
theorem lorentz (μ : Measure X) [SigmaFinite μ] (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    -- (a)
    (∀ f g : X → ℂ, f ∈ lorentzSpace hp.le μ → AEStronglyMeasurable g μ → weakSize q g μ < ∞ →
      Integrable (fun x => f x * g x) μ ∧
      ∫⁻ x, ‖f x * g x‖ₑ ∂μ ≤ testSize q g μ * lorentzSize p f μ) ∧
    -- (b)
    (∀ (Λ : lorentzSpace hp.le μ →ₗ[ℂ] ℂ) (K : ℝ), 0 ≤ K →
      (∀ f : lorentzSpace hp.le μ, ‖Λ f‖ ≤ K * (lorentzSize p (f : X → ℂ) μ).toReal) →
      ∃ g : X → ℂ, AEStronglyMeasurable g μ ∧ weakSize q g μ < ∞ ∧
        (∀ f : lorentzSpace hp.le μ, Λ f = ∫ x, (f : X → ℂ) x * g x ∂μ) ∧
        (∀ g' : X → ℂ, AEStronglyMeasurable g' μ → weakSize q g' μ < ∞ →
          (∀ f : lorentzSpace hp.le μ, Λ f = ∫ x, (f : X → ℂ) x * g' x ∂μ) → g' =ᵐ[μ] g) ∧
        IsLeast {C : ℝ | 0 ≤ C ∧
          ∀ f : lorentzSpace hp.le μ, ‖Λ f‖ ≤ C * (lorentzSize p (f : X → ℂ) μ).toReal}
          (testSize q g μ).toReal) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := by
    have h1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
    have h2 : 0 < 1 / p := by positivity
    have h3 : 0 < 1 / q := by linarith
    have h4 : 0 < q := one_div_pos.mp h3
    have h5 : 1 / q < 1 := by linarith
    rwa [div_lt_one h4] at h5
  -- a function in the weak space has a finite test size and is integrable on the sets `X_n`
  have hfinite : ∀ g : X → ℂ, AEStronglyMeasurable g μ → weakSize q g μ < ∞ →
      testSize q g μ < ∞ := fun g hg h =>
    (test_le_weak hq hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  have hloc : ∀ g : X → ℂ, AEStronglyMeasurable g μ → testSize q g μ < ∞ →
      ∀ n, IntegrableOn g (spanningSets μ n) μ := fun g hg h n =>
    ⟨hg.restrict, (setLIntegral_le_testSize (p := q) (measurableSet_spanningSets μ n)
      (measure_spanningSets_lt_top μ n)).trans_lt (ENNReal.mul_lt_top h
        (ENNReal.rpow_lt_top_of_nonneg (by
          have : 0 < 1 / p := by positivity
          linarith) (measure_spanningSets_lt_top μ n).ne))⟩
  have hmem : ∀ n, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
      (∀ x ∉ spanningSets μ n, f x = 0) → f ∈ lorentzSpace hp.le μ := fun n f hf h1 h0 =>
    (mem_of_bound hp.le hf.aestronglyMeasurable (measure_spanningSets_lt_top μ n).ne zero_le_one
      fun x => by
        by_cases hx : x ∈ spanningSets μ n
        · rw [indicator_of_mem hx]; exact h1 x
        · rw [indicator_of_notMem hx, h0 x hx, norm_zero]).1
  refine ⟨fun f g hf hg hw => ⟨(pairing hp0 hpq hf.1 hg hf.2 (hfinite g hg hw).ne).1,
    pairing_le hp0 hpq hf.1 hg hf.2⟩, fun Λ K hK hΛ => ?_⟩
  -- Steps 2, 3 and 4
  obtain ⟨g, hgm, hg⟩ := density hK hΛ
  have s3 : ∀ n (f : X → ℂ), Measurable f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
      (∀ x ∉ spanningSets μ n, f x = 0) → ext Λ f = ∫ x, f x * g x ∂μ := fun n f hf C hC h0 =>
    on_bounded hK hΛ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne
      (hg n).1 (hg n).2 hf hC h0
  have s4 : ∀ C : ℝ, 0 ≤ C →
      (∀ f : lorentzSpace hp.le μ, ‖Λ f‖ ≤ C * (lorentzSize p (f : X → ℂ) μ).toReal) →
      testSize q g μ ≤ ENNReal.ofReal C := fun C hC hΛC =>
    test_le hp.le hpq hC hgm.aestronglyMeasurable (fun n => (hg n).1) fun n f hf h1 h0 => by
      rw [← s3 n f hf 1 h1 h0]; exact ext_bound hC hΛC f
  have hgt : testSize q g μ < ∞ := (s4 K hK hΛ).trans_lt ENNReal.ofReal_lt_top
  have hgw : weakSize q g μ < ∞ := (weak_le_test hq hgm.aestronglyMeasurable).trans_lt hgt
  -- Step 5
  have s5 : ∀ f : lorentzSpace hp.le μ, Λ f = ∫ x, (f : X → ℂ) x * g x ∂μ := by
    intro ⟨f, hf⟩
    obtain ⟨F, hF, hfF⟩ := id hf.1
    have hFmem : F ∈ lorentzSpace hp.le μ :=
      ⟨hF.aestronglyMeasurable, by rw [← lorentzSize_congr hp0 hfF]; exact hf.2⟩
    -- `Λ` does not see a change on a null set
    have hΛF : ext Λ f = ext Λ F := by
      rw [← sub_eq_zero, ← ext_sub hf hFmem, ← norm_le_zero_iff]
      refine (ext_bound hK hΛ _).trans (le_of_eq ?_)
      rw [lorentzSize_congr hp0 (g := 0) (hfF.mono fun x hx => by simp [hx]), lorentzSize_zero hp0]
      simp
    rw [← ext_of hf, hΛF]
    show _ = ∫ x, f x * g x ∂μ
    rw [integral_congr_ae (g := fun x => F x * g x) (hfF.mono fun x hx => by simp only [hx])]
    let Fn : ℕ → X → ℂ := fun n => (spanningSets μ n ∩ {x | ‖F x‖ ≤ n}).indicator F
    have hFn : ∀ n, Measurable (Fn n) := fun n => hF.measurable.indicator
      ((measurableSet_spanningSets μ n).inter (measurableSet_le hF.measurable.norm measurable_const))
    have hFnmem : ∀ n, Fn n ∈ lorentzSpace hp.le μ := fun n =>
      ⟨(hFn n).aestronglyMeasurable, ((lorentzSize_mono hp0 (ae_of_all _ fun x =>
        norm_indicator_le_norm_self _ _)).trans_lt hFmem.2.lt_top).ne⟩
    have hsub : ∀ n, F - Fn n ∈ lorentzSpace hp.le μ := fun n => sub_mem hFmem (hFnmem n)
    have hlim : Tendsto (fun n => (lorentzSize p (F - Fn n) μ).toReal) atTop (𝓝 0) := by
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (truncation hp0 hF.measurable hFmem.2)
    have heq : ∀ n, ext Λ (Fn n) = ∫ x, Fn n x * g x ∂μ := fun n => by
      refine s3 n _ (hFn n) n (fun x => ?_) fun x hx =>
        indicator_of_notMem (fun h : x ∈ spanningSets μ n ∩ {x | ‖F x‖ ≤ n} => hx h.1) _
      by_cases hx : x ∈ spanningSets μ n ∩ {x | ‖F x‖ ≤ n}
      · simp only [Fn, indicator_of_mem hx]; exact hx.2
      · simp only [Fn, indicator_of_notMem hx, norm_zero]; positivity
    have l1 : Tendsto (fun n => ext Λ (Fn n)) atTop (𝓝 (ext Λ F)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hlim.const_mul K)
      rw [norm_sub_rev, ← ext_sub hFmem (hFnmem n)]
      exact ext_bound hK hΛ _
    have l2 : Tendsto (fun n => ∫ x, Fn n x * g x ∂μ) atTop (𝓝 (∫ x, F x * g x ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using hlim.const_mul (testSize q g μ).toReal)
      have p1 := pairing hp0 hpq hFmem.1 hgm.aestronglyMeasurable hFmem.2 hgt.ne
      have p2 := pairing hp0 hpq (hFnmem n).1 hgm.aestronglyMeasurable (hFnmem n).2 hgt.ne
      have p3 := pairing hp0 hpq (hsub n).1 hgm.aestronglyMeasurable (hsub n).2 hgt.ne
      rw [norm_sub_rev, ← integral_sub p1.1 p2.1]
      simpa only [Pi.sub_apply, sub_mul] using p3.2
    simp only [heq] at l1
    exact tendsto_nhds_unique l1 l2
  refine ⟨g, hgm.aestronglyMeasurable, hgw, s5, fun g' hg' hw' h' => ?_, ⟨ENNReal.toReal_nonneg,
    fun f => ?_⟩, fun C hC => ENNReal.toReal_le_of_le_ofReal hC.1 (s4 C hC.1 hC.2)⟩
  · -- uniqueness: Step 4 with `K = 0` for the difference
    have ht' := hfinite g' hg' hw'
    have hz : testSize q (g' - g) μ ≤ ENNReal.ofReal 0 := by
      refine test_le hp.le hpq le_rfl (hg'.sub hgm.aestronglyMeasurable)
        (fun n => (hloc g' hg' ht' n).sub (hg n).1) fun n f hf h1 h0 => ?_
      have hf' := hmem n f hf h1 h0
      have p1 := pairing hp0 hpq hf'.1 hg' hf'.2 ht'.ne
      have p2 := pairing hp0 hpq hf'.1 hgm.aestronglyMeasurable hf'.2 hgt.ne
      simp only [Pi.sub_apply, mul_sub]
      rw [integral_sub p1.1 p2.1, ← h' ⟨f, hf'⟩, ← s5 ⟨f, hf'⟩]
      simp
    rw [ENNReal.ofReal_zero] at hz
    have := ae_zero_of_weak (by linarith) (le_antisymm
      ((weak_le_test hq (hg'.sub hgm.aestronglyMeasurable)).trans hz) zero_le)
    exact this.mono fun x hx => sub_eq_zero.mp hx
  · rw [s5 f]
    exact (pairing hp0 hpq f.2.1 hgm.aestronglyMeasurable f.2.2 hgt.ne).2

end Arche.Lessons.Interpolation.Lorentz
