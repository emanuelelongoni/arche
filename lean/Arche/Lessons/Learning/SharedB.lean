import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import Arche.Lessons.Learning.Shatter

/-! Two samples of independent points: exchanges of corresponding points, means over random
signs, and the comparison of an event for one sample with an event for two samples. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
namespace Arche.Lessons.Learning.SharedB

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ}

/-- The distribution of `n` independent points with the distribution `μ`. -/
abbrev sample (n : ℕ) : Measure (Fin n → X) := Measure.pi fun _ => μ

/-- The distribution of two independent samples of `n` points. -/
abbrev two (n : ℕ) : Measure ((Fin n → X) × (Fin n → X)) := (sample μ n).prod (sample μ n)

omit [IsProbabilityMeasure μ] in
/-- Independent random points on any probability space have the joint distribution `sample`. -/
lemma law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Fin n → Ω → X) (hx : ∀ i, Measurable (x i)) (ind : iIndepFun x P)
    (hμ : ∀ i, P.map (x i) = μ) : P.map (fun ω i => x i ω) = sample μ n := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (hx i).aemeasurable).1 ind]
  simp only [hμ]

omit [IsProbabilityMeasure μ] in
/-- So the probability of an event for the points can be computed in the product space. -/
lemma transfer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Fin n → Ω → X) (hx : ∀ i, Measurable (x i)) (ind : iIndepFun x P)
    (hμ : ∀ i, P.map (x i) = μ) {B : Set (Fin n → X)} (hB : MeasurableSet B) :
    P.real {ω | (fun i => x i ω) ∈ B} = (sample μ n).real B := by
  rw [← law μ P x hx ind hμ, map_measureReal_apply (Measurable.of_eval hx) hB]
  rfl

/-- Exchange the points `x i` and `x' i` for all `i` with `σ i = true`. -/
def exchange (σ : Fin n → Bool) (p : (Fin n → X) × (Fin n → X)) : (Fin n → X) × (Fin n → X) :=
  (fun i => if σ i then p.2 i else p.1 i, fun i => if σ i then p.1 i else p.2 i)

/-- Exchanges do not change the joint distribution of the two samples. -/
lemma exchange_preserving (σ : Fin n → Bool) :
    MeasurePreserving (exchange (X := X) σ) (two μ n) (two μ n) := by
  have e := measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun _ => μ) (fun _ => μ)
  have s : MeasurePreserving (fun (q : Fin n → X × X) i => (if σ i then Prod.swap else id) (q i))
      (Measure.pi fun _ => μ.prod μ) (Measure.pi fun _ => μ.prod μ) := by
    refine measurePreserving_pi _ _ fun i => ?_
    split_ifs
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have h := (e.comp s).comp (e.symm _)
  convert h using 1
  funext p
  refine Prod.ext ?_ ?_ <;> funext i <;> by_cases hi : σ i <;>
    simp [exchange, hi, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- The integral over two samples is the integral of the mean over all exchanges. -/
lemma mean_exchange (F : (Fin n → X) × (Fin n → X) → ℝ) (hF : Integrable F (two μ n)) :
    ∫ p, F p ∂two μ n = ∫ p, (∑ σ : Fin n → Bool, F (exchange σ p)) / 2 ^ n ∂two μ n := by
  have each (σ : Fin n → Bool) : ∫ p, F (exchange σ p) ∂two μ n = ∫ p, F p ∂two μ n := by
    have h := exchange_preserving μ σ
    have := integral_map h.measurable.aemeasurable (f := F) (by
      rw [h.map_eq]; exact hF.aestronglyMeasurable)
    rw [← this, h.map_eq]
  have int (σ : Fin n → Bool) : Integrable (fun p => F (exchange σ p)) (two μ n) :=
    (exchange_preserving μ σ).integrable_comp_of_integrable hF
  rw [integral_div, integral_finsetSum _ fun σ _ => int σ]
  simp [each]

/-- If for each choice of the `2n` points the proportion of exchanges that lead into `B` is at most
`c`, then `B` has at most the probability `c`. -/
lemma real_le_of_exchange {B : Set ((Fin n → X) × (Fin n → X))} (hB : MeasurableSet B) (c : ℝ)
    (h : ∀ p, (#{σ : Fin n → Bool | exchange σ p ∈ B} : ℝ) / 2 ^ n ≤ c) :
    (two μ n).real B ≤ c := by
  have hi : Integrable (B.indicator (1 : (Fin n → X) × (Fin n → X) → ℝ)) (two μ n) := (integrable_const 1).indicator hB
  rw [← integral_indicator_one hB, mean_exchange μ _ hi]
  have i2 : Integrable (fun p => (∑ σ : Fin n → Bool, B.indicator (1 : (Fin n → X) × (Fin n → X) → ℝ) (exchange σ p)) / 2 ^ n)
      (two μ n) := (integrable_finsetSum _ fun σ _ =>
    (exchange_preserving μ σ).integrable_comp_of_integrable hi).div_const _
  refine (integral_mono i2 (integrable_const c) fun p => ?_).trans (by simp)
  refine le_trans (le_of_eq ?_) (h p)
  simp [Set.indicator_apply]

/-- The step with the second sample. If each first sample in `B` has second samples in the section
of `B'` with a probability of at least one half, then `P(B) ≤ 2 P(B')`. -/
lemma second_sample {B : Set (Fin n → X)} {B' : Set ((Fin n → X) × (Fin n → X))}
    (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (h : ∀ x ∈ B, 1 / 2 ≤ (sample μ n).real {y | (x, y) ∈ B'}) :
    (sample μ n).real B ≤ 2 * (two μ n).real B' := by
  have key : ∫ x, B.indicator (fun _ => (1 / 2 : ℝ)) x ∂sample μ n
      ≤ ∫ x, (sample μ n).real {y | (x, y) ∈ B'} ∂sample μ n := by
    refine integral_mono ((integrable_const _).indicator hB) ?_ fun x => ?_
    · exact Integrable.of_bound (measurable_measure_prodMk_left hB').ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    · by_cases hx : x ∈ B
      · simpa [hx] using h x hx
      · simp [hx, measureReal_nonneg]
  rw [integral_indicator_const _ hB] at key
  have e : ∫ x, (sample μ n).real {y | (x, y) ∈ B'} ∂sample μ n = (two μ n).real B' := by
    rw [measureReal_def, Measure.prod_apply hB', ← integral_toReal
      (measurable_measure_prodMk_left hB').aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  rw [e, smul_eq_mul] at key
  linarith

/-- A union bound over traces. The event for `A` depends only on `t A`, the values `t A` for `A` in
`C` lie in a set of at most `g` elements, and each event has at most the proportion `c`. -/
lemma union_traces {ι T : Type*} [Fintype ι] {S : Type*} (C : Set S) (t : S → T) (g : ℕ)
    (fin : (t '' C).Finite) (hg : (t '' C).ncard ≤ g) (Q : S → ι → Prop)
    (dep : ∀ A ∈ C, ∀ B ∈ C, t A = t B → ∀ i, Q A i → Q B i) (c : ℝ) (hc : 0 ≤ c)
    (each : ∀ A ∈ C, (#{i | Q A i} : ℝ) ≤ c) :
    (#{i | ∃ A ∈ C, Q A i} : ℝ) ≤ g * c := by
  have : ∀ v : T, ∃ s : Finset ι, (#s : ℝ) ≤ c ∧ ∀ A ∈ C, t A = v → ∀ i, Q A i → i ∈ s := by
    intro v
    by_cases h : ∃ A ∈ C, t A = v
    · obtain ⟨A, hA, rfl⟩ := h
      exact ⟨({i | Q A i} : Finset ι), each A hA, fun B hB e i hi => by
        simpa using dep B hB A hA e i hi⟩
    · push Not at h
      exact ⟨∅, by simpa using hc, fun A hA e => absurd e (h A hA)⟩
  choose s hs hs' using this
  have sub : ({i | ∃ A ∈ C, Q A i} : Finset ι) ⊆ fin.toFinset.biUnion s := by
    intro i hi
    obtain ⟨A, hA, hi⟩ := (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨t A, by simpa using ⟨A, hA, rfl⟩, hs' _ A hA rfl i hi⟩
  calc (#{i | ∃ A ∈ C, Q A i} : ℝ) ≤ ∑ v ∈ fin.toFinset, (#(s v) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ v ∈ fin.toFinset, c := sum_le_sum fun v _ => hs v
    _ = (t '' C).ncard * c := by rw [sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ fin]
    _ ≤ g * c := by gcongr

/-- The union bound over the traces of a class on the `2n` points of two samples: if the event `Q A`
for the exchanges depends only on which of the `2n` points belong to `A`, at most `π(2n)` cases have
to be considered. -/
lemma union_growth {X : Type*} {n : ℕ} (C : Set (Set X)) (p : (Fin n → X) × (Fin n → X))
    (Q : Set X → (Fin n → Bool) → Prop)
    (dep : ∀ A B, (∀ i, p.1 i ∈ A ↔ p.1 i ∈ B) → (∀ i, p.2 i ∈ A ↔ p.2 i ∈ B) →
      ∀ σ, Q A σ → Q B σ) (c : ℝ) (hc : 0 ≤ c)
    (each : ∀ A ∈ C, (#{σ | Q A σ} : ℝ) / 2 ^ n ≤ c) :
    (#{σ | ∃ A ∈ C, Q A σ} : ℝ) / 2 ^ n ≤ Shatter.growth C (2 * n) * c := by
  have g := Shatter.patterns_ncard_le_growth C (Sum.elim p.1 p.2)
  rw [show Fintype.card (Fin n ⊕ Fin n) = 2 * n by simp [two_mul]] at g
  have h := union_traces C (fun A i => Sum.elim p.1 p.2 i ∈ A) (Shatter.growth C (2 * n))
    (Shatter.patterns_finite C (Sum.elim p.1 p.2)) g Q
    (fun A _ B _ e => dep A B (fun i => iff_of_eq (congrFun e (Sum.inl i)))
      fun i => iff_of_eq (congrFun e (Sum.inr i))) (c * 2 ^ n) (by positivity)
    fun A hA => (div_le_iff₀ (by positivity)).1 (each A hA)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The number of points of a sample in `A`. -/
def hits (x : Fin n → X) (A : Set X) : ℝ := #{i | x i ∈ A}

omit [MeasurableSpace X] in
lemma hits_eq (x : Fin n → X) (A : Set X) : hits x A = ∑ i, A.indicator (1 : X → ℝ) (x i) := by
  simp [hits, Set.indicator_apply]

lemma measurable_hits {A : Set X} (hA : MeasurableSet A) :
    Measurable fun x : Fin n → X => hits x A := by
  simp only [hits_eq]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_one.indicator hA).comp (measurable_pi_apply i)

/-- The number of hits has the expectation `n μ(A)`. -/
lemma mean_hits {A : Set X} (hA : MeasurableSet A) :
    ∫ x, hits x A ∂sample μ n = n * μ.real A := by
  simp only [hits_eq]
  rw [integral_finsetSum]
  · have (i : Fin n) : ∫ x, A.indicator (1 : X → ℝ) (x i) ∂sample μ n = μ.real A := by
      rw [← integral_indicator_one hA]
      exact integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := A.indicator (1 : X → ℝ))
        (measurable_one.indicator hA).aestronglyMeasurable
    simp [this]
  · intro i _
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable
      ((integrable_const (1 : ℝ)).indicator hA)

/-- The number of hits has the variance `n μ(A)(1-μ(A))`. -/
lemma var_hits {A : Set X} (hA : MeasurableSet A) :
    Var[fun x : Fin n → X => hits x A; sample μ n] = n * (μ.real A * (1 - μ.real A)) := by
  have m : MemLp (A.indicator (1 : X → ℝ)) 2 μ := (memLp_const 1).indicator hA.nullMeasurableSet
  have e : (fun x : Fin n → X => hits x A) = ∑ i, fun x => A.indicator (1 : X → ℝ) (x i) := by
    funext x; simp [hits_eq]
  have v : Var[A.indicator (1 : X → ℝ); μ] = μ.real A * (1 - μ.real A) := by
    rw [variance_eq_sub m, integral_indicator_one hA,
      show A.indicator (1 : X → ℝ) ^ 2 = A.indicator 1 by
        funext x; by_cases h : x ∈ A <;> simp [h], integral_indicator_one hA]
    ring
  rw [e, variance_sum_pi (X := fun _ => A.indicator (1 : X → ℝ)) fun _ => m]
  simp [v]

/-- Chebyshev's inequality for the number of hits. -/
lemma chebyshev_hits {A : Set X} (hA : MeasurableSet A) {c : ℝ} (hc : 0 < c) :
    (sample μ n).real {x | c ≤ |hits x A - n * μ.real A|} ≤
      n * (μ.real A * (1 - μ.real A)) / c ^ 2 := by
  have b : MemLp (fun x : Fin n → X => hits x A) 2 (sample μ n) :=
    MemLp.of_bound (measurable_hits hA).aestronglyMeasurable n (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by simp [hits])]
      simpa [hits] using card_le_univ ({i | x i ∈ A} : Finset (Fin n)))
  have h := meas_ge_le_variance_div_sq b hc
  rw [mean_hits μ hA, var_hits μ hA] at h
  refine ENNReal.toReal_le_of_le_ofReal ?_ h
  have := measureReal_nonneg (μ := μ) (s := A)
  have := measureReal_le_one (μ := μ) (s := A)
  have : 0 ≤ 1 - μ.real A := by linarith
  positivity

end Arche.Lessons.Learning.SharedB
