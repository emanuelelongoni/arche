import Arche.Lessons.Brownian.StoppingTimes
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Steps 1 and 2 of `prob.brownian.markov.proof`: a process that starts afresh after each fixed
time starts afresh after each finite stopping time. This is written for values in a normed space, so
that it can be used for Brownian motion on the line and in `ℝⁿ`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Arche.Lessons.Brownian.Restart
open StoppingTimes

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E]
  [MeasurableSpace E] {B : ℝ≥0 → Ω → E}

/-- After each fixed time `s` the motion `B_{s+t} - B_s` is independent of `F_s`, and it has the
same distribution as `B`. All paths are continuous and start in `0`. -/
structure Restarts (B : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  continuous : ∀ ω, Continuous fun t => B t ω
  indep : ∀ s, Indep (past B s) (MeasurableSpace.comap (fun ω t => B (s + t) ω - B s ω) inferInstance) P
  law : ∀ s, P.map (fun ω t => B (s + t) ω - B s ω) = P.map fun ω t => B t ω

/-- `W_t = B_{τ+t} - B_τ`. (Where `τ = ∞`, here `0` takes the place of `τ`.) -/
def after (B : ℝ≥0 → Ω → E) (τ : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : E :=
  B ((τ ω).toNNReal + t) ω - B (τ ω).toNNReal ω

section
variable {F : Type*} [MeasurableSpace F] {A : Set Ω} {X : Ω → F}

/-- If the event `A` is independent of `X`, then `E(1_A g(X)) = P(A) E g(X)`. -/
theorem restrict_map (hX : Measurable X)
    (h : ∀ C, MeasurableSet C → P (A ∩ X ⁻¹' C) = P A * P (X ⁻¹' C)) :
    (P.restrict A).map X = P A • P.map X := by
  ext C hC
  rw [Measure.map_apply hX hC, Measure.restrict_apply (hX hC), inter_comm, h C hC,
    smul_apply, Measure.map_apply hX hC, smul_eq_mul]

theorem setIntegral_of_indep [TopologicalSpace F] [BorelSpace F] [SecondCountableTopology F]
    (hX : Measurable X) (h : ∀ C, MeasurableSet C → P (A ∩ X ⁻¹' C) = P A * P (X ⁻¹' C))
    (g : F →ᵇ ℝ) : ∫ ω in A, g (X ω) ∂P = P.real A * ∫ ω, g (X ω) ∂P := by
  have m (μ : Measure F) : AEStronglyMeasurable g μ :=
    g.continuous.measurable.aestronglyMeasurable
  rw [← integral_map hX.aemeasurable (m _), restrict_map hX h, integral_smul_measure,
    integral_map hX.aemeasurable (m _), smul_eq_mul, Measure.real]

end

theorem indep_process_aux {Ω Ω' S E : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → Ω'}
    (hY : Measurable Y) {X : S → Ω → E} (hX : ∀ s, Measurable (X s))
    (h : ∀ I : Finset S,
      Indep (m.comap Y) (MeasurableSpace.comap (fun ω (i : I) => X i ω) inferInstance) P) :
    Indep (m.comap Y) (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) P :=
  (IndepFun_iff_Indep _ _ _).1 (IndepFun.indepFun_process hY hX fun I =>
    (IndepFun_iff_Indep _ _ _).2 (h I))

/-- A `σ`-algebra that is independent of all finite vectors of a process is independent of the
process. -/
theorem indep_process {Ω S E : Type*} [MeasurableSpace E] {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) {X : S → Ω → E}
    (hX : ∀ s, Measurable (X s))
    (h : ∀ I : Finset S,
      Indep m (MeasurableSpace.comap (fun ω (i : I) => X i ω) inferInstance) P) :
    Indep m (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) P := by
  have e : m.comap (id : Ω → Ω) = m := MeasurableSpace.comap_id
  have := indep_process_aux (P := P) (m := m) (Y := (id : Ω → Ω)) (measurable_id'' hm) hX
  rw [e] at this
  exact this h

namespace Restarts
variable [BorelSpace E] [SecondCountableTopology E] {τ : Ω → ℝ≥0∞}

theorem measurable_after (h : Restarts B P) (hτ : Measurable τ) (t : ℝ≥0) :
    Measurable (after B τ t) :=
  (measurable_eval h.measurable h.continuous (hτ.ennreal_toNNReal.add_const t)).sub
    (measurable_eval h.measurable h.continuous hτ.ennreal_toNNReal)

/-- For a fixed time `s` and `A ∈ F_s`. -/
theorem fixed (h : Restarts B P) {κ : Type*} [Finite κ] (t : κ → ℝ≥0) (g : (κ → E) →ᵇ ℝ) (s : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[past B s] A) :
    ∫ ω in A, g (fun i => B (s + t i) ω - B s ω) ∂P =
      P.real A * ∫ ω, g (fun i => B (t i) ω) ∂P := by
  have := Fintype.ofFinite κ
  have mv : Measurable fun (x : ℝ≥0 → E) i => x (t i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (t i)
  have m1 : Measurable fun ω (r : ℝ≥0) => B (s + r) ω - B s ω :=
    measurable_pi_iff.2 fun r => (h.measurable _).sub (h.measurable _)
  have m2 : Measurable fun ω (r : ℝ≥0) => B r ω := measurable_pi_iff.2 h.measurable
  have key := setIntegral_of_indep (P := P) (A := A) (X := fun ω i => B (s + t i) ω - B s ω)
    (mv.comp m1) (fun C hC => ?_) g
  · rw [key]
    have e := congrArg (fun μ : Measure (ℝ≥0 → E) => ∫ x, g (fun i => x (t i)) ∂μ) (h.law s)
    have m (μ : Measure (ℝ≥0 → E)) : AEStronglyMeasurable (fun x => g fun i => x (t i)) μ :=
      (g.continuous.measurable.comp mv).aestronglyMeasurable
    rw [integral_map m1.aemeasurable (m _), integral_map m2.aemeasurable (m _)] at e
    rw [e]
  · exact (Indep_iff _ _ _).1 (h.indep s) _ _ hA ⟨_, mv hC, rfl⟩

variable [IsProbabilityMeasure P]

/-- Step 1: the equation holds for `τ_k` instead of `τ`. -/
theorem step1 (h : Restarts B P) (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) {A : Set Ω}
    (hA : MeasurableSet[pastAt hτ] A) {κ : Type*} [Finite κ] (t : κ → ℝ≥0) (g : (κ → E) →ᵇ ℝ)
    (k : ℕ) :
    ∫ ω in A, g (fun i => B (up k (τ ω).toNNReal + t i) ω - B (up k (τ ω).toNNReal) ω) ∂P =
      P.real A * ∫ ω, g (fun i => B (t i) ω) ∂P := by
  have := Fintype.ofFinite κ
  -- the events `A ∩ {τ_k = s}` for `s = (j+1) 2^{-k}`
  let S (j : ℕ) : Set Ω := A ∩ {ω | τ ω < ∞ ∧ up k (τ ω).toNNReal = (j + 1 : ℕ) / 2 ^ k}
  have hS (j : ℕ) : MeasurableSet[past B ((j + 1 : ℕ) / 2 ^ k)] (S j) := measurableSet_up hτ hA k j
  have hS' (j : ℕ) : MeasurableSet (S j) := past_le h.measurable _ _ (hS j)
  have hd : Pairwise (Function.onFun Disjoint S) := fun i j hij => by
    refine Set.disjoint_left.2 fun ω h1 h2 => hij ?_
    have := h1.2.2.symm.trans h2.2.2
    rw [div_left_inj₀ (by positivity)] at this
    exact Nat.succ_injective (by exact_mod_cast this)
  have hU : A =ᵐ[P] ⋃ j, S j := by
    filter_upwards [hf] with ω hω
    refine ⟨fun h1 => (mem_iUnion (s := S)).2 ⟨⌊2 ^ k * (τ ω).toNNReal⌋₊, h1, hω, rfl⟩, fun h1 => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    exact hj.1
  have ms : Measurable fun ω => up k (τ ω).toNNReal :=
    (measurable_up k).comp (hτ.measurable h.measurable).ennreal_toNNReal
  have mX : Measurable fun ω i => B (up k (τ ω).toNNReal + t i) ω - B (up k (τ ω).toNNReal) ω :=
    measurable_pi_iff.2 fun i =>
      (measurable_eval h.measurable h.continuous (ms.add_const _)).sub
        (measurable_eval h.measurable h.continuous ms)
  have ig : Integrable (fun ω => g fun i => B (up k (τ ω).toNNReal + t i) ω -
      B (up k (τ ω).toNNReal) ω) P :=
    .of_bound (g.continuous.measurable.comp mX).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun ω => g.norm_coe_le_norm _)
  have s1 := hasSum_integral_iUnion hS' hd ig.integrableOn
  have s2 : HasSum (fun j => P.real (S j) * ∫ ω, g (fun i => B (t i) ω) ∂P)
      (P.real (⋃ j, S j) * ∫ ω, g (fun i => B (t i) ω) ∂P) := by
    refine HasSum.mul_right _ ?_
    have := hasSum_integral_iUnion hS' hd (integrable_const (μ := P) (1 : ℝ)).integrableOn
    simpa using this
  have e (j : ℕ) : ∫ ω in S j, g (fun i => B (up k (τ ω).toNNReal + t i) ω -
      B (up k (τ ω).toNNReal) ω) ∂P = P.real (S j) * ∫ ω, g (fun i => B (t i) ω) ∂P := by
    rw [← h.fixed t g _ (hS j)]
    refine setIntegral_congr_fun (hS' j) fun ω hω => ?_
    simp only [hω.2.2]
  simp_rw [e] at s1
  rw [setIntegral_congr_set hU, s1.unique s2, measureReal_congr hU]

/-- Step 2: the equation holds for `τ`. -/
theorem step2 (h : Restarts B P) (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) {A : Set Ω}
    (hA : MeasurableSet[pastAt hτ] A) {κ : Type*} [Finite κ] (t : κ → ℝ≥0) (g : (κ → E) →ᵇ ℝ) :
    ∫ ω in A, g (fun i => after B τ (t i) ω) ∂P = P.real A * ∫ ω, g (fun i => B (t i) ω) ∂P := by
  have := Fintype.ofFinite κ
  have ms (k : ℕ) : Measurable fun ω => up k (τ ω).toNNReal :=
    (measurable_up k).comp (hτ.measurable h.measurable).ennreal_toNNReal
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k => ?_)
    (integrable_const _) (fun k => ae_of_all _ fun ω => g.norm_coe_le_norm _)
    (ae_of_all _ fun ω => ?_)) ((tendsto_congr (h.step1 hτ hf hA t g)).2 tendsto_const_nhds)
  · refine (g.continuous.measurable.comp (measurable_pi_iff.2 fun i => ?_)).aestronglyMeasurable
    exact (measurable_eval h.measurable h.continuous ((ms k).add_const _)).sub
        (measurable_eval h.measurable h.continuous (ms k))
  · refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
    have h1 := tendsto_up (τ ω).toNNReal
    exact (((h.continuous ω).tendsto _).comp (h1.add_const (t i))).sub
      (((h.continuous ω).tendsto _).comp h1)

/-- The vectors `(W_{t_1}, …, W_{t_m})`, on the event `A ∈ F_τ`. -/
theorem vectors (h : Restarts B P) (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) {A : Set Ω}
    (hA : MeasurableSet[pastAt hτ] A) {κ : Type*} [Finite κ] (t : κ → ℝ≥0) :
    (P.restrict A).map (fun ω i => after B τ (t i) ω) = P A • P.map fun ω i => B (t i) ω := by
  have := Fintype.ofFinite κ
  have m1 : Measurable fun ω i => after B τ (t i) ω :=
    measurable_pi_iff.2 fun i => h.measurable_after (hτ.measurable h.measurable) (t i)
  have m2 : Measurable fun ω i => B (t i) ω := measurable_pi_iff.2 fun i => h.measurable _
  have : IsFiniteMeasure (P A • P.map fun ω i => B (t i) ω) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have m (μ : Measure (κ → E)) : AEStronglyMeasurable g μ :=
    g.continuous.measurable.aestronglyMeasurable
  rw [integral_map m1.aemeasurable (m _), h.step2 hτ hf hA, integral_smul_measure,
    integral_map m2.aemeasurable (m _), smul_eq_mul, Measure.real]

/-- With the whole space as `A`: the process `W` has the distribution of `B`. -/
theorem law_after (h : Restarts B P) (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) :
    P.map (fun ω t => after B τ t ω) = P.map fun ω t => B t ω := by
  rw [map_eq_iff_forall_finset_map_restrict_eq
    (measurable_pi_iff.2 (h.measurable_after (hτ.measurable h.measurable))).aemeasurable
    (measurable_pi_iff.2 h.measurable).aemeasurable]
  intro I
  have := h.vectors hτ hf (A := univ) (@MeasurableSet.univ _ (pastAt hτ)) fun i : I => i.1
  rwa [Measure.restrict_univ, measure_univ, one_smul] at this

/-- `W` is independent of `F_τ`. -/
theorem indep_after (h : Restarts B P) (hτ : IsStoppingTime B τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) :
    Indep (pastAt hτ) (MeasurableSpace.comap (fun ω t => after B τ t ω) inferInstance) P := by
  have mW := h.measurable_after (hτ.measurable h.measurable)
  refine indep_process (pastAt_le hτ) mW fun I => (Indep_iff _ _ _).2 fun A D hA hD => ?_
  obtain ⟨C, hC, rfl⟩ := hD
  have mI : Measurable fun ω (i : I) => after B τ i ω := measurable_pi_iff.2 fun i => mW i
  have e (A : Set Ω) (hA : MeasurableSet[pastAt hτ] A) :
      P (A ∩ (fun ω (i : I) => after B τ i ω) ⁻¹' C) = P A * P.map (fun ω (i : I) => B i ω) C := by
    have := congrArg (fun μ => μ C) (h.vectors hτ hf hA fun i : I => i.1)
    simp only [smul_apply, smul_eq_mul] at this
    rw [← this, Measure.map_apply mI hC, Measure.restrict_apply (mI hC), inter_comm]
  have e1 := e univ (@MeasurableSet.univ _ (pastAt hτ))
  rw [univ_inter, measure_univ, one_mul] at e1
  rw [e A hA, e1]

/-- Step 3 (Blumenthal): each event in `⋂_{t>0} F_t` has the probability `0` or `1`. -/
theorem zero_one (h : Restarts B P) {A : Set Ω} (hA : ∀ t : ℝ≥0, 0 < t → MeasurableSet[past B t] A) :
    P A = 0 ∨ P A = 1 := by
  have hτ : IsStoppingTime B fun _ => 0 := isStoppingTime_const 0
  have hA' : MeasurableSet[pastAt hτ] A :=
    ⟨past_le h.measurable _ _ (hA 1 one_pos), fun t ht => by simpa [ht] using hA t ht⟩
  have hi := h.indep_after hτ (ae_of_all _ fun _ => ENNReal.zero_lt_top)
  have e : (fun ω t => after B (fun _ => 0) t ω) = fun ω t => B t ω := by
    ext ω t; simp [after, h.zero]
  rw [e] at hi
  -- `A` belongs to the `σ`-algebra that the `B_t` generate
  have hA2 : MeasurableSet[MeasurableSpace.comap (fun ω t => B t ω) inferInstance] A := by
    refine (iSup_le fun s => ?_ : past B 1 ≤ _) A (hA 1 one_pos)
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨_, measurable_pi_apply s.1 hC, rfl⟩
  have := (Indep_iff _ _ _).1 hi A A hA' hA2
  rw [inter_self] at this
  rcases eq_or_ne (P A) 0 with h0 | h0
  · exact .inl h0
  · exact .inr ((ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 this.symm)

end Restarts

end Arche.Lessons.Brownian.Restart
