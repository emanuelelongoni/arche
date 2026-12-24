import Arche.Lessons.Statistics.DeFinettiFrequencies

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.FalseFinite
open SharedB

/-- The formula for two results with the mixing law `ν`. -/
def Pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : Ω → Fin 2)
    (ν : Measure unitInterval) : Prop :=
  ∀ e₁ e₂ : Fin 2, P.real {ω | X₁ ω = e₁ ∧ X₂ ω = e₂} =
    ∫ p : unitInterval, (p : ℝ) ^ ((e₁ : ℕ) + e₂) * (1 - (p : ℝ)) ^ (2 - e₁ - e₂ : ℕ) ∂ν

/-- The claim: two exchangeable results are a mixture of coins. -/
def Claim : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X₁ X₂ : Ω → Fin 2),
    Measurable X₁ → Measurable X₂ →
    P.real {ω | X₁ ω = 1 ∧ X₂ ω = 0} = P.real {ω | X₁ ω = 0 ∧ X₂ ω = 1} →
    ∃ ν : Measure unitInterval, IsProbabilityMeasure ν ∧ Pair P X₁ X₂ ν

/-- The orders in which the two balls, numbered `0` and `1`, are drawn. -/
abbrev Draws := Equiv.Perm (Fin 2)

instance : MeasurableSpace Draws := ⊤

/-- Both orders are equally likely. -/
def urn : Measure Draws := uniformOn Set.univ

instance : IsProbabilityMeasure urn := by unfold urn; infer_instance

lemma urn_real (q : Draws → Prop) [DecidablePred q] :
    urn.real {σ | q σ} = (Finset.univ.filter q).card / 2 := by
  rw [urn, measureReal_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    ENNReal.toReal_div, ENNReal.toReal_natCast, Fintype.card_perm, Fintype.card_fin]
  congr 2
  · congr 1; ext σ; simp

/-- The results of the two draws exclude each other. -/
lemma table : urn.real {σ | σ 0 = 1 ∧ σ 1 = 0} = 1 / 2 ∧ urn.real {σ | σ 0 = 0 ∧ σ 1 = 1} = 1 / 2 ∧
    urn.real {σ | σ 0 = 1 ∧ σ 1 = 1} = 0 ∧ urn.real {σ | σ 0 = 1} = 1 / 2 := by
  simp only [urn_real]
  rw [show (Finset.univ.filter fun σ : Draws => σ 0 = 1 ∧ σ 1 = 0).card = 1 by decide,
    show (Finset.univ.filter fun σ : Draws => σ 0 = 0 ∧ σ 1 = 1).card = 1 by decide,
    show (Finset.univ.filter fun σ : Draws => σ 0 = 1 ∧ σ 1 = 1).card = 0 by decide,
    show (Finset.univ.filter fun σ : Draws => σ 0 = 1).card = 1 by decide]
  norm_num

/-- No law on `[0,1]` mixes coins to the two draws. -/
lemma none (ν : Measure unitInterval) [IsProbabilityMeasure ν] :
    ¬ Pair urn (fun σ => σ 0) (fun σ => σ 1) ν := by
  intro h
  have h11 := h 1 1
  have h10 := h 1 0
  rw [table.2.2.1] at h11
  rw [table.1] at h10
  have z : ∀ᵐ p : unitInterval ∂ν, (p : ℝ) = 0 := by
    have i : Integrable (fun p : unitInterval => (p : ℝ) ^ 2) ν :=
      (by fun_prop : Continuous fun p : unitInterval => (p : ℝ) ^ 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have q : ∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν = 0 := by simpa using h11.symm
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) i).mp q] with p hp
    exact pow_eq_zero_iff two_ne_zero |>.mp hp
  have : ∫ p : unitInterval, (p : ℝ) ^ (((1 : Fin 2) : ℕ) + (0 : Fin 2)) *
      (1 - (p : ℝ)) ^ (2 - (1 : Fin 2) - (0 : Fin 2) : ℕ) ∂ν = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) (z.mono fun p hp => by simp [hp])]
    simp
  rw [this] at h10
  norm_num at h10

/-- For a mixture of coins the two results attract each other. -/
lemma attract {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ : Ω → Fin 2} (m₁ : Measurable X₁) (m₂ : Measurable X₂) {ν : Measure unitInterval}
    [IsProbabilityMeasure ν] (h : Pair P X₁ X₂ ν) :
    P.real {ω | X₁ ω = 1 ∧ X₂ ω = 1} - P.real {ω | X₁ ω = 1} ^ 2 =
      ∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν - (∫ p : unitInterval, (p : ℝ) ∂ν) ^ 2 ∧
    0 ≤ ∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν - (∫ p : unitInterval, (p : ℝ) ∂ν) ^ 2 := by
  have int {f : unitInterval → ℝ} (c : Continuous f) : Integrable f ν :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have one : P.real {ω | X₁ ω = 1} = ∫ p : unitInterval, (p : ℝ) ∂ν := by
    have s : {ω | X₁ ω = 1} = {ω | X₁ ω = 1 ∧ X₂ ω = 0} ∪ {ω | X₁ ω = 1 ∧ X₂ ω = 1} := by
      ext ω
      have : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      have := this (X₂ ω)
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      tauto
    have d : Disjoint {ω | X₁ ω = 1 ∧ X₂ ω = 0} {ω | X₁ ω = 1 ∧ X₂ ω = 1} := by
      rw [Set.disjoint_left]
      rintro ω ⟨_, a⟩ ⟨_, b⟩
      rw [a] at b; exact absurd b (by decide)
    rw [s, measureReal_union d ((m₁ (measurableSet_singleton 1)).inter
      (m₂ (measurableSet_singleton 1))), h 1 0, h 1 1, ← integral_add (int (by fun_prop))
      (int (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp
    ring
  constructor
  · rw [one, h 1 1]; simp
  · set a := ∫ p : unitInterval, (p : ℝ) ∂ν with ha
    have v : 0 ≤ ∫ p : unitInterval, ((p : ℝ) - a) ^ 2 ∂ν := integral_nonneg fun p => sq_nonneg _
    have e (p : unitInterval) : ((p : ℝ) - a) ^ 2 = (p : ℝ) ^ 2 - 2 * a * p + a ^ 2 := by ring
    simp only [e] at v
    rw [integral_add (f := fun p : unitInterval => (p : ℝ) ^ 2 - 2 * a * p)
        (int (by fun_prop)) (integrable_const _),
      integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_const_mul, ← ha] at v
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at v
    linarith

/-- prob.statistics.false-finite.witness. Two draws without replacement refute the claim. The
last three parts are the remarks: mixtures attract, here the difference is `-1/4`, and in an
infinite exchangeable sequence no two results repel each other. -/
theorem witness :
    (urn.real {σ | σ 0 = 1 ∧ σ 1 = 0} = 1 / 2 ∧ urn.real {σ | σ 0 = 0 ∧ σ 1 = 1} = 1 / 2 ∧
      urn.real {σ | σ 0 = 1 ∧ σ 1 = 1} = 0) ∧
    (¬ ∃ ν : Measure unitInterval, IsProbabilityMeasure ν ∧
      Pair urn (fun σ => σ 0) (fun σ => σ 1) ν) ∧
    ¬ Claim ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → Fin 2), Measurable X₁ → Measurable X₂ → ∀ (ν : Measure unitInterval)
      [IsProbabilityMeasure ν], Pair P X₁ X₂ ν →
      P.real {ω | X₁ ω = 1 ∧ X₂ ω = 1} - P.real {ω | X₁ ω = 1} ^ 2 =
        ∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν - (∫ p : unitInterval, (p : ℝ) ∂ν) ^ 2 ∧
      0 ≤ ∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν - (∫ p : unitInterval, (p : ℝ) ∂ν) ^ 2) ∧
    urn.real {σ | σ 0 = 1 ∧ σ 1 = 1} - urn.real {σ | σ 0 = 1} ^ 2 = -1 / 4 ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin 2), (∀ i, Measurable (X i)) → Exchangeable P X →
      0 ≤ P.real {ω | X 0 ω = 1 ∧ X 1 ω = 1} - P.real {ω | X 0 ω = 1} ^ 2) := by
  have no : ¬ ∃ ν : Measure unitInterval, IsProbabilityMeasure ν ∧
      Pair urn (fun σ => σ 0) (fun σ => σ 1) ν := fun ⟨ν, _, h⟩ => none ν h
  refine ⟨⟨table.1, table.2.1, table.2.2.1⟩, no, fun claim => ?_,
    fun P _ X₁ X₂ m₁ m₂ ν _ h => attract m₁ m₂ h, ?_, fun P _ X m h => ?_⟩
  · exact no (claim urn _ _ Measurable.of_discrete Measurable.of_discrete
      (table.1.trans table.2.1.symm))
  · rw [table.2.2.1, table.2.2.2]; norm_num
  · obtain ⟨ν, ⟨_, mix⟩, _⟩ := (DeFinettiFrequencies.deFinetti m).1 h
    have p : Pair P (X 0) (X 1) ν := by
      intro e₁ e₂
      have := mix 2 (by norm_num) ![e₁, e₂]
      have w : word X ![e₁, e₂] = {ω | X 0 ω = e₁ ∧ X 1 ω = e₂} := by
        ext ω; simp [word, Fin.forall_fin_two]
      rw [w] at this
      rw [this]
      simp [ones, Fin.sum_univ_two, Nat.sub_sub]
    obtain ⟨a, b⟩ := attract (m 0) (m 1) p
    rw [a]; exact b

end Arche.Lessons.Statistics.FalseFinite
