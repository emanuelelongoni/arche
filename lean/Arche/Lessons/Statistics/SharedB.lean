import Mathlib.Probability.StrongLaw
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Definitions shared by the certificates of the family `prob.statistics`. Sequences start at
the index zero, so that the observation `X (i+1)` of the text is `X i` here. -/

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace Arche.Lessons.Statistics.SharedB

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- `p ≥ 0` is a density of the law `P` for `μ` (prob.statistics.model). -/
structure Density (μ P : Measure S) (p : S → ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  law : ∀ A, MeasurableSet A → P A = ∫⁻ x in A, ENNReal.ofReal (p x) ∂μ

/-- The affinity of two densities (prob.statistics.affinity). -/
def affinity (μ : Measure S) (p q : S → ℝ) : ℝ := ∫ x, √(p x * q x) ∂μ

/-- Independent observations `X 0, X 1, …`, each with the law `L`. -/
structure Sample (P : Measure Ω) (L : Measure S) (X : ℕ → Ω → S) : Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  law : ∀ i, P.map (X i) = L

/-- The product of the first `n` density quotients. -/
def ratio (p q : S → ℝ) (X : ℕ → Ω → S) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ Finset.range n, q (X i ω) / p (X i ω)

/-- The first `n` results are `e`. -/
def word (X : ℕ → Ω → Fin 2) {n : ℕ} (e : Fin n → Fin 2) : Set Ω := {ω | ∀ i : Fin n, X i ω = e i}

/-- The sum of a list of zeros and ones. -/
def ones {n : ℕ} (e : Fin n → Fin 2) : ℕ := ∑ i, (e i : ℕ)

/-- The order of the results does not matter (prob.statistics.de-finetti). -/
def Exchangeable (P : Measure Ω) (X : ℕ → Ω → Fin 2) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (e : Fin n → Fin 2) (π : Equiv.Perm (Fin n)),
    P.real (word X e) = P.real (word X (e ∘ π))

/-- The formula of de Finetti's theorem with the mixing law `ν` on `[0,1]`. -/
def Mixture (P : Measure Ω) (X : ℕ → Ω → Fin 2) (ν : Measure unitInterval) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ e : Fin n → Fin 2,
    P.real (word X e) = ∫ p : unitInterval, (p : ℝ) ^ ones e * (1 - (p : ℝ)) ^ (n - ones e) ∂ν

/-- The bootstrap probability: all lists of `n` indices below `n` are equally likely. -/
def boot (n : ℕ) : Measure (Fin n → Fin n) := uniformOn Set.univ

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (boot n) := by
  unfold boot; infer_instance

/-! ### Lists of zeros and ones -/

lemma ones_eq_card {n : ℕ} (e : Fin n → Fin 2) :
    ones e = (Finset.univ.filter fun i => e i = 1).card := by
  rw [ones, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ x : Fin 2, (x : ℕ) = if x = 1 then 1 else 0 := by decide
  exact this _

lemma ones_le {n : ℕ} (e : Fin n → Fin 2) : ones e ≤ n := by
  rw [ones_eq_card]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

lemma ones_comp {n : ℕ} (e : Fin n → Fin 2) (π : Equiv.Perm (Fin n)) : ones (e ∘ π) = ones e :=
  Equiv.sum_comp π fun i => (e i : ℕ)

/-- There are `n` over `k` lists of length `n` with the sum `k`. -/
lemma card_ones (n k : ℕ) :
    (Finset.univ.filter fun e : Fin n → Fin 2 => ones e = k).card = n.choose k := by
  rw [← Finset.card_fin n, ← Finset.card_powersetCard, Finset.card_fin]
  refine Finset.card_nbij' (fun e => Finset.univ.filter fun i => e i = 1)
    (fun s i => if i ∈ s then 1 else 0) ?_ ?_ ?_ ?_
  · intro e he
    simpa [ones_eq_card, Finset.mem_powersetCard] using he
  · intro s hs
    simpa [ones_eq_card, Finset.mem_powersetCard] using hs
  · intro e _
    funext i
    have : ∀ x : Fin 2, (if x = 1 then (1 : Fin 2) else 0) = x := by decide
    simpa using this (e i)
  · intro s _
    ext i
    simp

/-- Sum over all lists by grouping them after their sum. -/
lemma group (n : ℕ) (h : ℕ → ℝ) :
    ∑ e : Fin n → Fin 2, h (ones e) = ∑ k : Fin (n + 1), n.choose k * h k := by
  rw [Fin.sum_univ_eq_sum_range fun k => (n.choose k : ℝ) * h k,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1)) (g := ones)
      fun e _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (ones_le e))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], Finset.sum_const,
    card_ones, nsmul_eq_mul]

/-- The converse of the theorem: the formula depends on `n` and the sum only. -/
lemma Mixture.exchangeable {P : Measure Ω} {X : ℕ → Ω → Fin 2} {ν : Measure unitInterval}
    (h : Mixture P X ν) : Exchangeable P X := by
  intro n hn e π
  rw [h n hn e, h n hn (e ∘ π), ones_comp]

lemma word_measurable {X : ℕ → Ω → Fin 2} (m : ∀ i, Measurable (X i)) {n : ℕ}
    (e : Fin n → Fin 2) : MeasurableSet (word X e) := by
  simp only [word, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => m i (measurableSet_singleton _)

/-- The mean of a function of the first `n` results. -/
lemma expand {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Fin 2}
    (m : ∀ i, Measurable (X i)) {n : ℕ} (g : (Fin n → Fin 2) → ℝ) :
    ∫ ω, g (fun i => X i ω) ∂P = ∑ e, P.real (word X e) * g e := by
  have mm : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval fun i => m i
  rw [← integral_map (f := g) mm.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mm.aemeasurable).mpr inferInstance
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_measureReal_apply mm (measurableSet_singleton e), smul_eq_mul]
  congr 2
  ext ω
  simp [word, funext_iff]

/-- A law on `[0,1]` is determined by the integrals of the continuous functions. The indicator
of `[0,t]` is a decreasing limit of functions that are linear between `t` and `t + 1/(j+1)`. -/
lemma law_of_tests (ν ν' : Measure unitInterval) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : ∀ f : C(unitInterval, ℝ), ∫ p, f p ∂ν = ∫ p, f p ∂ν') :
    ν = ν' := by
  apply Measure.ext_of_Iic
  intro t
  let g (j : ℕ) (x : unitInterval) : ℝ := max 0 (min 1 (1 - (j + 1) * ((x : ℝ) - t)))
  have c (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  have b (j : ℕ) (x : unitInterval) : ‖g j x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have lim (x : unitInterval) :
      Tendsto (fun j => g j x) atTop (𝓝 ((Set.Iic t).indicator (fun _ => (1 : ℝ)) x)) := by
    by_cases hx : x ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hx)]
      refine tendsto_const_nhds.congr fun j => ?_
      have : (x : ℝ) - t ≤ 0 := sub_nonpos.mpr hx
      have : ((j : ℝ) + 1) * ((x : ℝ) - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      simp only [g]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      have d : 0 < (x : ℝ) - t := sub_pos.mpr (not_le.mp hx)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((x : ℝ) - t))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      have : 1 < ((j : ℝ) + 1) * ((x : ℝ) - t) := by
        rw [div_lt_iff₀ d] at hN
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
      simp only [g]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have int (ρ : Measure unitInterval) [IsProbabilityMeasure ρ] :
      Tendsto (fun j => ∫ x, g j x ∂ρ) atTop (𝓝 (ρ.real (Set.Iic t))) := by
    have e : ρ.real (Set.Iic t) = ∫ x, (Set.Iic t).indicator (fun _ => (1 : ℝ)) x ∂ρ := by
      rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
    rw [e]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (c j).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall (b j)) (Eventually.of_forall lim)
  have q := tendsto_nhds_unique ((int ν).congr fun j => h ⟨g j, c j⟩) (int ν')
  exact (measureReal_eq_measureReal_iff).mp q

end Arche.Lessons.Statistics.SharedB
