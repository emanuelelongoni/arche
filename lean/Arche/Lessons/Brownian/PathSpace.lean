import Arche.Lessons.Brownian.Markov

/-! The space of continuous paths, and what `prob.brownian.markov` says about a function of the
point `X_τ` and of the motion after `τ`: the point may be held fixed. This is used in
`prob.brownian.dirichlet.proof` and `prob.brownian.recurrence.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.PathSpace
open StoppingTimes Restart

variable {Ω Ω' E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The continuous paths, with the `σ`-algebra that the values at the times `t` generate. -/
abbrev Paths (E : Type*) [TopologicalSpace E] := {w : ℝ≥0 → E // Continuous w}

/-- The path of a process as a point of the space of paths. -/
def toPaths {Ω : Type*} (X : ℝ≥0 → Ω → E) (c : ∀ ω, Continuous fun t => X t ω) (ω : Ω) : Paths E :=
  ⟨fun t => X t ω, c ω⟩

theorem measurable_toPaths {X : ℝ≥0 → Ω → E} (m : ∀ t, Measurable (X t))
    (c : ∀ ω, Continuous fun t => X t ω) : Measurable (toPaths X c) :=
  (measurable_pi_iff.2 m).subtype_mk

/-- Processes with the same distribution have the same distribution on the space of paths. -/
theorem map_toPaths_eq {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω' → E} (mX : ∀ t, Measurable (X t))
    (cX : ∀ ω, Continuous fun t => X t ω) (mY : ∀ t, Measurable (Y t))
    (cY : ∀ ω, Continuous fun t => Y t ω)
    (e : P.map (fun ω t => X t ω) = P'.map fun ω t => Y t ω) :
    P.map (toPaths X cX) = P'.map (toPaths Y cY) := by
  ext C hC
  obtain ⟨D, hD, rfl⟩ := hC
  rw [Measure.map_apply (measurable_toPaths mX cX) (measurable_subtypeVal hD),
    Measure.map_apply (measurable_toPaths mY cY) (measurable_subtypeVal hD)]
  have := congrArg (fun μ => μ D) e
  rwa [Measure.map_apply (measurable_pi_iff.2 mX) hD, Measure.map_apply (measurable_pi_iff.2 mY) hD]
    at this

section Functionals
variable [BorelSpace E] [SecondCountableTopology E] [PseudoMetricSpace F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F]

omit [BorelSpace E] [SecondCountableTopology E] [PseudoMetricSpace F] [BorelSpace F]
  [SecondCountableTopology F] in
theorem measurable_value_at (t : ℝ≥0) : Measurable fun p : F × Paths E => (p.1, p.2.1 t) :=
  measurable_fst.prodMk ((measurable_pi_apply t).comp (measurable_subtypeVal.comp measurable_snd))

omit [SecondCountableTopology F] in
/-- The first time at which `(y, w_t)` is in a closed set is measurable in `(y, w)`. -/
theorem measurable_first {S : Set (F × E)} (hS : IsClosed S) :
    Measurable fun p : F × Paths E => first S 0 fun t => (p.1, p.2.1 t) :=
  (isStoppingTime_first (B := fun t (p : F × Paths E) => (p.1, p.2.1 t))
    (fun p => continuous_const.prodMk p.2.2) hS 0).measurable measurable_value_at

omit [SecondCountableTopology F] in
/-- So is the place of the path at this time. -/
theorem measurable_place {S : Set (F × E)} (hS : IsClosed S) :
    Measurable fun p : F × Paths E => p.2.1 (first S 0 fun t => (p.1, p.2.1 t)).toNNReal :=
  measurable_eval (B := fun t (p : F × Paths E) => p.2.1 t)
    (fun t => measurable_snd.comp (measurable_value_at t)) (fun p => p.2.2)
    (measurable_first hS).ennreal_toNNReal

end Functionals

variable {X : ℝ≥0 → Ω → E} {τ : Ω → ℝ≥0∞}

section Past
variable [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace Ω] in
/-- `X_{min(τ, q)}` belongs to `F_q`. -/
theorem measurable_stopped (c : ∀ ω, Continuous fun t => X t ω) (hτ : IsStoppingTime X τ) (q : ℝ≥0) :
    Measurable[past X q] fun ω => X (min (τ ω) q).toNNReal ω := by
  have h1 : Measurable[past X q] fun ω => min (τ ω) q := by
    refine @measurable_of_lt _ (past X q) _ fun x => ?_
    rcases lt_or_ge (q : ℝ≥0∞) x with hx | hx
    · convert @MeasurableSet.univ _ (past X q)
      ext ω; simp [hx]
    · lift x to ℝ≥0 using (hx.trans_lt ENNReal.coe_lt_top).ne
      have : (fun ω => min (τ ω) q) ⁻¹' Iio (x : ℝ≥0∞) = {ω | τ ω < x} := by
        ext ω; simp [hx.not_gt]
      rw [this]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with rfl | h0
      · simp
      · exact past_mono (by exact_mod_cast hx) _ (hτ x h0)
  have h2 := @measurable_eval _ _ _ _ _ (past X q) _ (fun s => X (min s q))
    (fun s => measurable_past (min_le_right _ _))
    (fun ω => (c ω).comp (continuous_id.min continuous_const)) _
    (@Measurable.ennreal_toNNReal _ (past X q) _ h1)
  convert h2 using 2 with ω
  congr 1
  refine (min_eq_left ?_).symm
  exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)

/-- `X_τ` belongs to `F_τ`. -/
theorem measurable_at (m : ∀ t, Measurable (X t)) (c : ∀ ω, Continuous fun t => X t ω)
    (hτ : IsStoppingTime X τ) : Measurable[pastAt hτ] fun ω => X (τ ω).toNNReal ω := by
  intro C hC
  refine ⟨measurable_eval m c (hτ.measurable m).ennreal_toNNReal hC, fun t ht => ?_⟩
  have : (fun ω => X (τ ω).toNNReal ω) ⁻¹' C ∩ {ω | τ ω < t} =
      (fun ω => X (min (τ ω) t).toNNReal ω) ⁻¹' C ∩ {ω | τ ω < t} := by
    ext ω
    refine and_congr_left fun (h : τ ω < t) => ?_
    simp only [mem_preimage, min_eq_left h.le]
  rw [this]
  exact (measurable_stopped c hτ t hC).inter (hτ t ht)

end Past

section Freeze
variable [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] [MeasurableSpace F]

/-- The motion after `τ`, as a point of the space of paths. -/
noncomputable def later (c : ∀ ω, Continuous fun t => X t ω) (τ : Ω → ℝ≥0∞) : Ω → Paths E :=
  toPaths (after X τ) (Markov.continuous_after c τ)

/-- On an event `A ∈ F_τ`, the distribution of `(Y, W)` is a product if `Y` belongs to `F_τ` and `W`
is the motion after `τ`. -/
theorem pair_law (h : Restarts X P) (hτ : IsStoppingTime X τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) {A : Set Ω}
    (hA : MeasurableSet[pastAt hτ] A) {Y : Ω → F} (hY : Measurable[pastAt hτ] Y) :
    (P.restrict A).map (fun ω => (Y ω, later h.continuous τ ω)) =
      ((P.restrict A).map Y).prod (P.map (toPaths X h.continuous)) := by
  have mA := h.measurable_after (hτ.measurable h.measurable)
  have mW : Measurable (later h.continuous τ) := measurable_toPaths mA _
  have mY : Measurable Y := hY.mono (pastAt_le hτ) le_rfl
  have mX := measurable_toPaths h.measurable h.continuous
  refine (Measure.prod_eq fun C D hC hD => ?_).symm
  have e : P.map (later h.continuous τ) = P.map (toPaths X h.continuous) :=
    map_toPaths_eq mA _ h.measurable _ (h.law_after hτ hf)
  rw [← e, Measure.map_apply (mY.prodMk mW) (hC.prod hD), Measure.map_apply mY hC,
    Measure.map_apply mW hD, Measure.restrict_apply ((mY.prodMk mW) (hC.prod hD)),
    Measure.restrict_apply (mY hC)]
  obtain ⟨D', hD', rfl⟩ := hD
  have := (Indep_iff _ _ _).1 (h.indep_after hτ hf) (Y ⁻¹' C ∩ A) _
    (@MeasurableSet.inter _ (pastAt hτ) _ _ (hY hC) hA) ⟨D', hD', rfl⟩
  rw [show later h.continuous τ ⁻¹' (Subtype.val ⁻¹' D') = (fun ω t => after X τ t ω) ⁻¹' D' from rfl,
    ← this]
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_prod]
  exact and_right_comm

/-- In a mean value over `A ∈ F_τ`, a variable `Y` of `F_τ` may be held fixed while the motion after
`τ` is replaced by an independent copy of `X`. -/
theorem freeze (h : Restarts X P) (hτ : IsStoppingTime X τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞) {A : Set Ω}
    (hA : MeasurableSet[pastAt hτ] A) {Y : Ω → F} (hY : Measurable[pastAt hτ] Y)
    {G : F × Paths E → ℝ} (mG : Measurable G) {M : ℝ} (hM : ∀ p, ‖G p‖ ≤ M) :
    ∫ ω in A, G (Y ω, later h.continuous τ ω) ∂P =
      ∫ ω in A, ∫ ω', G (Y ω, toPaths X h.continuous ω') ∂P ∂P := by
  have mW : Measurable (later h.continuous τ) :=
    measurable_toPaths (h.measurable_after (hτ.measurable h.measurable)) _
  have mY : Measurable Y := hY.mono (pastAt_le hτ) le_rfl
  have mX := measurable_toPaths h.measurable h.continuous
  rw [← integral_map (f := G) (mY.prodMk mW).aemeasurable mG.aestronglyMeasurable,
    pair_law h hτ hf hA hY, integral_prod _ (.of_bound mG.aestronglyMeasurable M (ae_of_all _ hM)),
    integral_map mY.aemeasurable mG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_map mX.aemeasurable (mG.comp measurable_prodMk_left).aestronglyMeasurable

/-- The same for probabilities. -/
theorem freeze_prob (h : Restarts X P) (hτ : IsStoppingTime X τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞)
    {Y : Ω → F} (hY : Measurable[pastAt hτ] Y) {D : Set (F × Paths E)} (hD : MeasurableSet D) :
    P {ω | (Y ω, later h.continuous τ ω) ∈ D} =
      ∫⁻ ω, P {ω' | (Y ω, toPaths X h.continuous ω') ∈ D} ∂P := by
  have mW : Measurable (later h.continuous τ) :=
    measurable_toPaths (h.measurable_after (hτ.measurable h.measurable)) _
  have mY : Measurable Y := hY.mono (pastAt_le hτ) le_rfl
  have mX := measurable_toPaths h.measurable h.continuous
  have e := pair_law h hτ hf (@MeasurableSet.univ _ (pastAt hτ)) hY
  rw [Measure.restrict_univ] at e
  rw [show {ω | (Y ω, later h.continuous τ ω) ∈ D} = (fun ω => (Y ω, later h.continuous τ ω)) ⁻¹' D
    from rfl, ← Measure.map_apply (mY.prodMk mW) hD, e, Measure.prod_apply hD,
    lintegral_map (measurable_measure_prodMk_left hD) mY]
  refine lintegral_congr fun ω => ?_
  exact Measure.map_apply mX (measurable_prodMk_left hD)

/-- If almost surely an event occurs for each fixed value of `Y`, it occurs almost surely. -/
theorem freeze_ae (h : Restarts X P) (hτ : IsStoppingTime X τ) (hf : ∀ᵐ ω ∂P, τ ω < ∞)
    {Y : Ω → F} (hY : Measurable[pastAt hτ] Y) {D : Set (F × Paths E)} (hD : MeasurableSet D)
    (hY' : ∀ᵐ ω ∂P, ∀ᵐ ω' ∂P, (Y ω, toPaths X h.continuous ω') ∈ D) :
    ∀ᵐ ω ∂P, (Y ω, later h.continuous τ ω) ∈ D := by
  have := freeze_prob h hτ hf hY hD.compl
  rw [lintegral_eq_zero_iff' ?_ |>.2 ?_] at this
  · exact this
  · refine Measurable.aemeasurable ?_
    have mX := measurable_toPaths h.measurable h.continuous
    have e : (fun ω => P {ω' | (Y ω, toPaths X h.continuous ω') ∈ Dᶜ}) =
        fun ω => P.map (toPaths X h.continuous) (Prod.mk (Y ω) ⁻¹' Dᶜ) :=
      funext fun ω => (Measure.map_apply mX (measurable_prodMk_left hD.compl)).symm
    rw [e]
    exact (measurable_measure_prodMk_left hD.compl).comp (hY.mono (pastAt_le hτ) le_rfl)
  · filter_upwards [hY'] with ω hω using hω

end Freeze

end Arche.Lessons.Brownian.PathSpace
