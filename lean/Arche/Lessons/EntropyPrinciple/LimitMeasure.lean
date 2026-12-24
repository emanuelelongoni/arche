import Arche.Lessons.EntropyPrinciple.Entropy
import Arche.Lessons.IntervalAndLattices.Correspondence

/-! Step 4 of top.dynamics.variational-principle.proof: the averaged measures and their limit. -/


open Filter Topology MeasureTheory Finset Real Function
open scoped Classical ENNReal
noncomputable section
namespace Arche.Lessons.EntropyPrinciple.LimitMeasure
open Arche.Lessons.EntropyPrinciple.Entropy

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X} {μ : Measure X}

/-! ### Step 4 -/

lemma cint (ν : Measure X) [IsFiniteMeasure ν] (g : C(X,ℝ)) : Integrable g ν :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Alaoglu's theorem gives a subsequence along which all integrals converge, and Riesz's theorem
gives the limit measure. It is invariant if the measures are so in the limit. -/
lemma extract (hT : Continuous T) (κ : ℕ → Measure X) (pr : ∀ j, IsProbabilityMeasure (κ j))
    (inv : ∀ g : C(X,ℝ), Tendsto (fun j => ∫ x, g (T x) ∂κ j - ∫ x, g x ∂κ j) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      MeasurePreserving T μ μ ∧
      ∀ g : C(X,ℝ), Tendsto (fun j => ∫ x, g x ∂κ (ψ j)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  let L (j : ℕ) : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, g x ∂κ j
      map_add' := fun f g => integral_add (cint _ f) (cint _ g)
      map_smul' := fun c g => integral_const_mul c _ }
  have bd (j) (g : C(X,ℝ)) : ‖L j g‖ ≤ 1 * ‖g‖ := by
    have := norm_integral_le_of_norm_le_const (μ := κ j)
      (Eventually.of_forall fun x => g.norm_coe_le_norm x)
    rw [probReal_univ, mul_one] at this
    rw [one_mul]; exact this
  let Λ (j : ℕ) : WeakDual ℝ C(X,ℝ) := StrongDual.toWeakDual ((L j).mkContinuous 1 (bd j))
  obtain ⟨a,-,ψ,hψ,lim⟩ := WeakDual.isSeqCompact_closedBall ℝ C(X,ℝ) 0 1 (x := Λ) fun j => by
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ C(X,ℝ))).mpr
      ((L j).mkContinuous_norm_le zero_le_one (bd j))
  have ev (g : C(X,ℝ)) : Tendsto (fun j => ∫ x, g x ∂κ (ψ j)) atTop (𝓝 (a g)) :=
    ((WeakDual.continuous_eval continuous_id g).tendsto a).comp lim
  let I : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => a g, map_add' := fun f g => map_add a f g, map_smul' := fun c g => map_smul a c g }
  have mean : Ergodic.InvariantMean.Mean ⟨T,hT⟩ I := by
    refine ⟨?_,fun g hg => ?_,fun g => ?_⟩
    · exact tendsto_nhds_unique (ev 1) (by simp)
    · exact ge_of_tendsto' (ev g) fun j => integral_nonneg fun x => hg x
    · have := (ev (g.comp ⟨T,hT⟩)).sub (ev g)
      exact sub_eq_zero.mp (tendsto_nhds_unique this ((inv g).comp hψ.tendsto_atTop))
  obtain ⟨μ,hμ,mp,rep⟩ := IntervalAndLattices.Correspondence.represent ⟨T,hT⟩ I mean
  exact ⟨ψ,hψ,μ,hμ,mp,fun g => (rep g) ▸ ev g⟩

omit [CompactSpace X] in
/-- `limsup μ_j(F) ≤ μ(F)` for closed `F`, with the functions `max(0, 1 - r d(x,F))`. -/
lemma closed_upper [CompactSpace X] {κ : ℕ → Measure X} (pr : ∀ j, IsProbabilityMeasure (κ j))
    [IsProbabilityMeasure μ]
    (lim : ∀ g : C(X,ℝ), Tendsto (fun j => ∫ x, g x ∂κ j) atTop (𝓝 (∫ x, g x ∂μ)))
    {F : Set X} (hF : IsClosed F) {c : ℝ} (hc : μ.real F < c) :
    ∀ᶠ j in atTop, (κ j).real F < c := by
  rcases F.eq_empty_or_nonempty with rfl|ne
  · simp only [measureReal_empty] at hc ⊢
    exact Eventually.of_forall fun _ => hc
  let g (r : ℕ) : C(X,ℝ) := ⟨fun x => max 0 (1 - r * Metric.infDist x F),
    by have := Metric.continuous_infDist_pt F; fun_prop⟩
  have g0 (r x) : 0 ≤ g r x := le_max_left _ _
  have g1 (r x) : g r x ≤ 1 := max_le zero_le_one
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg r) Metric.infDist_nonneg))
  have gF (r) {x} (hx : x ∈ F) : g r x = 1 := by
    simp [g, Metric.infDist_zero_of_mem hx]
  have conv : Tendsto (fun r => ∫ x, g r x ∂μ) atTop (𝓝 (μ.real F)) := by
    rw [← integral_indicator_one hF.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => (g r).continuous.aestronglyMeasurable) (integrable_const _)
      (fun r => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (g0 r x)]; exact g1 r x)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ F
    · simp [gF _ hx, hx]
    have d : 0 < Metric.infDist x F := (hF.notMem_iff_infDist_pos ne).mp hx
    rw [Set.indicator_of_notMem hx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually_ge_atTop 1] with r hr
    exact (max_eq_left (sub_nonpos.mpr hr)).symm
  obtain ⟨r,hr⟩ := (conv.eventually_lt_const hc).exists
  filter_upwards [(lim (g r)).eventually_lt_const hr] with j hj
  refine lt_of_le_of_lt ?_ hj
  rw [← integral_indicator_one hF.measurableSet]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hF.measurableSet) (cint _ _) fun x => ?_
  by_cases hx : x ∈ F
  · simp [hx, gF _ hx]
  · simpa [hx] using g0 r x

/-- `μ_j(A) → μ(A)` for every Borel set `A` with `μ(∂A) = 0`, from the closure of `A` and the
complement of its interior. -/
lemma null_frontier {κ : ℕ → Measure X} (pr : ∀ j, IsProbabilityMeasure (κ j))
    [IsProbabilityMeasure μ]
    (lim : ∀ g : C(X,ℝ), Tendsto (fun j => ∫ x, g x ∂κ j) atTop (𝓝 (∫ x, g x ∂μ)))
    {A : Set X} (hA : μ (frontier A) = 0) :
    Tendsto (fun j => (κ j).real A) atTop (𝓝 (μ.real A)) := by
  have cl : μ.real (closure A) ≤ μ.real A := by
    have : closure A ⊆ A ∪ frontier A := fun x hx => by
      by_cases h : x ∈ interior A
      exacts [.inl (interior_subset h), .inr ⟨hx,h⟩]
    refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
    simp [measureReal_def, hA]
  have int : μ.real A ≤ μ.real (interior A) := by
    have : A ⊆ interior A ∪ frontier A := fun x hx => by
      by_cases h : x ∈ interior A
      exacts [.inl h, .inr ⟨subset_closure hx,h⟩]
    refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
    simp [measureReal_def, hA]
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · have := closed_upper pr lim (F := (interior A)ᶜ) isOpen_interior.isClosed_compl
      (c := 1 - c) (by rw [probReal_compl_eq_one_sub isOpen_interior.measurableSet]; linarith)
    filter_upwards [this] with j hj
    rw [probReal_compl_eq_one_sub isOpen_interior.measurableSet] at hj
    have := measureReal_mono (μ := κ j) (interior_subset (s := A))
    linarith
  · filter_upwards [closed_upper pr lim isClosed_closure (cl.trans_lt hc)] with j hj
    exact (measureReal_mono subset_closure).trans_lt hj

/-- `ν_n`: equal weights on the points of a finite family. -/
def unif {N : ℕ} (a : Fin N → X) : Measure X := avg fun i => Measure.dirac (a i)
/-- `μ_n = (1/n) ∑_{i<n} ν(T^{-i} ·)`. -/
def orb (T : X → X) (ν : Measure X) (n : ℕ) : Measure X := avg fun i : Fin n => ν.map T^[i.val]

omit [CompactSpace X] in
lemma orb_prob (hT : Continuous T) (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (orb T ν n) :=
  have (i : Fin n) : IsProbabilityMeasure (ν.map T^[i.val]) :=
    (Measure.isProbabilityMeasure_map_iff (hT.iterate _).measurable.aemeasurable).mpr ‹_›
  avg_prob hn

/-- `|∫ g∘T dμ_n - ∫ g dμ_n| ≤ 2‖g‖/n`. -/
lemma orb_inv (hT : Continuous T) (ν : Measure X) [IsProbabilityMeasure ν] {n : ℕ}
    (g : C(X,ℝ)) : |∫ x, g (T x) ∂orb T ν n - ∫ x, g x ∂orb T ν n| ≤ 2 * ‖g‖ / n := by
  have (i : Fin n) : IsProbabilityMeasure (ν.map T^[i.val]) :=
    (Measure.isProbabilityMeasure_map_iff (hT.iterate _).measurable.aemeasurable).mpr ‹_›
  let G (i : ℕ) := ∫ x, g (T^[i] x) ∂ν
  have a : ∫ x, g x ∂orb T ν n = (n:ℝ)⁻¹ * ∑ i ∈ range n, G i := by
    rw [orb, avg_integral fun i => cint _ g, ← Fin.sum_univ_eq_sum_range]
    congr 1
    exact sum_congr rfl fun i _ => integral_map (hT.iterate _).measurable.aemeasurable
      g.continuous.aestronglyMeasurable
  have b : ∫ x, g (T x) ∂orb T ν n = (n:ℝ)⁻¹ * ∑ i ∈ range n, G (i+1) := by
    rw [orb, avg_integral (G := fun x => g (T x)) fun i => cint _ (g.comp ⟨T,hT⟩),
      ← Fin.sum_univ_eq_sum_range (fun i => G (i+1))]
    congr 1
    refine sum_congr rfl fun i _ => (integral_map (hT.iterate _).measurable.aemeasurable
      (g.continuous.comp hT).aestronglyMeasurable).trans ?_
    simp only [G, iterate_succ_apply', comp_apply]
  have bd (i) : |G i| ≤ ‖g‖ := by
    have := norm_integral_le_of_norm_le_const (μ := ν)
      (Eventually.of_forall fun x => g.norm_coe_le_norm (T^[i] x))
    simpa using this
  rw [a, b, ← mul_sub, ← sum_sub_distrib, sum_range_sub, abs_mul, abs_of_nonneg (by positivity),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [abs_sub (G n) (G 0), bd n, bd 0]

end Arche.Lessons.EntropyPrinciple.LimitMeasure
